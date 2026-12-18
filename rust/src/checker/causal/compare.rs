use std::collections::BTreeMap;

use super::eval::Ctx;
use super::values::{ferr, intern_tag, kerr, m, show, undetermined, Fail, CV, R};
use crate::checker::common::{self, spec_v02_shapes, J};
use crate::{Bound, ErrorCode, KernelError, Rat};

pub(super) fn jrat(j: &J) -> Option<Rat> {
    match j {
        J::Num(s) | J::Str(s) => match s.split_once('/') {
            Some((a, b)) => {
                let num = crate::BigInt::from_decimal(a.trim()).ok()?;
                let den = crate::BigInt::from_decimal(b.trim()).ok()?;
                Rat::ratio_big(num, den).ok()
            }
            None => crate::BigInt::from_decimal(s.trim()).ok().map(Rat::from_bigint),
        },
        _ => None,
    }
}

pub(super) fn jshow(j: &J) -> String {
    match j {
        J::Null => "null".into(),
        J::Bool(b) => b.to_string(),
        J::Num(s) => s.clone(),
        J::Str(s) => format!("{s:?}"),
        J::Arr(a) => format!("[{}]", a.iter().map(jshow).collect::<Vec<_>>().join(", ")),
        J::Obj(o) => {
            format!("{{{}}}", o.iter().map(|(k, v)| format!("{k}: {}", jshow(v))).collect::<Vec<_>>().join(", "))
        }
    }
}

pub(super) fn same(v: &CV, j: &J) -> bool {
    match (v, j) {
        (CV::B(b), J::Bool(c)) => b == c,
        (CV::Q(r), _) => jrat(j) == Some(*r),
        (CV::L(xs), J::Arr(ys)) => xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same(x, y)),
        _ => false,
    }
}

fn check_bound(b: &Bound<Rat>, j: &J) -> bool {
    match b {
        Bound::Interval { lo, hi } => {
            let iv = j.get("interval").map(J::arr).unwrap_or(&[]);
            iv.len() == 2 && jrat(&iv[0]) == Some(*lo) && jrat(&iv[1]) == Some(*hi)
        }
        Bound::Estimator(eb) => {
            j.get("estimator").map(J::str) == Some(eb.name()) && j.get("value").and_then(jrat) == Some(*eb.value())
        }
    }
}

/// v0.2 record `{est: {est, n, bound: [lo, hi] | {estimator, params: {r}}}, estimator: rule}`.
/// The crate's bernoulli bound value is the variance r(1−r), derived from params.r.
fn check_est_v02(v: &CV, j: &J) -> Result<(), String> {
    let CV::Est(e) = v else { return Err(format!("got {} (not an Est)", show(v))) };
    let inner = j.get("est").ok_or("record needs est")?;
    let bound_ok = match (e.bound(), inner.get("bound")) {
        (Bound::Interval { lo, hi }, Some(J::Arr(iv))) => {
            iv.len() == 2 && jrat(&iv[0]) == Some(*lo) && jrat(&iv[1]) == Some(*hi)
        }
        (Bound::Estimator(eb), Some(b @ J::Obj(_))) => {
            // the record names a registry entry and its params; the crate's value is the
            // entry's value for those params (bernoulli: the variance r(1−r), not a bound)
            let name = eb.name();
            let value = *eb.value();
            b.get("estimator").map(J::str) == Some(name)
                && crate::library::estreg::lookup(name).is_some_and(|entry| {
                    let ps: Option<Vec<Rat>> =
                        entry.params().iter().map(|p| b.get("params").and_then(|q| q.get(p)).and_then(jrat)).collect();
                    ps.and_then(|ps| entry.bound(&ps).ok())
                        .is_some_and(|b2| matches!(b2, Bound::Estimator(eb2) if *eb2.value() == value))
                })
        }
        _ => false,
    };
    let ok = inner.get("est").and_then(jrat) == Some(*e.declassify_for_report())
        && inner.get("n").and_then(J::int) == Some(e.n().value() as i128)
        && j.get("estimator").map(J::str) == Some(e.rule())
        && bound_ok;
    if ok {
        Ok(())
    } else {
        Err(format!("got {}", show(v)))
    }
}

fn check_est(v: &CV, j: &J) -> Result<(), String> {
    if spec_v02_shapes() {
        return check_est_v02(v, j);
    }
    let n_ok = |n: u128| j.get("n").and_then(J::int) == Some(n as i128);
    let rule_ok = |r: &str| j.get("rule").map(J::str) == Some(r);
    let ok = match v {
        CV::Est(e) => {
            jrat(j.get("value").unwrap_or(&J::Null)) == Some(*e.declassify_for_report())
                && n_ok(e.n().value())
                && rule_ok(e.rule())
                && j.get("bound").is_some_and(|b| check_bound(e.bound(), b))
        }
        CV::EstB(e) => {
            matches!(j.get("value"), Some(J::Bool(b)) if b == e.declassify_for_report())
                && n_ok(e.n().value())
                && rule_ok(e.rule())
                && j.get("bound").is_some_and(|b| check_bound(e.bound(), b))
        }
        _ => false,
    };
    if ok {
        Ok(())
    } else {
        Err(format!("got {}", show(v)))
    }
}

// ----------------------------------------------------------------------------- methods

pub(super) fn new_ctx(c: &J) -> R<Ctx> {
    let mut cx = Ctx { env: BTreeMap::new(), tags: BTreeMap::new(), sym_nonzero: Vec::new(), q_lim: None };
    for (k, v) in c.get("tags").map(J::obj).unwrap_or(&[]) {
        cx.tags.insert(k.clone(), intern_tag(v.str()));
    }
    for (k, v) in c.get("inputs").map(J::obj).unwrap_or(&[]) {
        cx.env.insert(k.clone(), jval(v)?);
    }
    Ok(cx)
}

fn jval(v: &J) -> R<CV> {
    match v {
        J::Arr(xs) => Ok(CV::L(xs.iter().map(jval).collect::<R<_>>()?)),
        J::Bool(b) => Ok(CV::B(*b)),
        _ => jrat(v).map(CV::Q).ok_or_else(|| Fail::M(format!("bad literal {}", jshow(v)))),
    }
}

pub(super) fn run_lets(cx: &mut Ctx, c: &J) -> R<()> {
    for l in c.get("let").map(J::arr).unwrap_or(&[]) {
        let pair = l.arr();
        if pair.len() != 2 {
            return ferr("let entry must be a [name, expr] pair");
        }
        let (name, src) = (pair[0].str().to_string(), pair[1].str());
        let v = cx.eval_str(src)?;
        cx.env.insert(name, v);
    }
    Ok(())
}

pub(super) fn check_expect(cx: &Ctx, c: &J) -> R<()> {
    for (k, want) in c.get("expect").map(J::obj).unwrap_or(&[]) {
        let got = cx.env.get(k).ok_or_else(|| Fail::M(format!("{k} not computed")))?;
        if matches!(got, CV::Undet) {
            return undetermined();
        }
        if !same(got, want) {
            return m(format!("{k}: crate = {}, suite = {}", show(got), jshow(want)));
        }
    }
    for k in c.get("expect_exact").map(J::arr).unwrap_or(&[]) {
        match cx.env.get(k.str()) {
            Some(CV::Undet) => return undetermined(),
            Some(CV::Est(_) | CV::EstB(_)) | None => return m(format!("{} should be exact", k.str())),
            _ => {}
        }
    }
    for (k, want) in c.get("expect_est").map(J::obj).unwrap_or(&[]) {
        let got = cx.env.get(k).ok_or_else(|| Fail::M(format!("{k} not computed")))?;
        check_est(got, want).map_err(|g| Fail::M(format!("{k}: crate {g}, suite {}", jshow(want))))?;
    }
    Ok(())
}

pub(super) fn m_compute(c: &J) -> R<()> {
    let mut q_lim = None;
    if let Some(d) = c.get("domain") {
        let g = d.get("grain").map(J::str).unwrap_or("Q");
        if g != "Q" {
            return Err(Fail::U(format!("causal evaluator only supports Q, not domain {}", jshow(d))));
        }
        if let Some(wj) = d.get("width") {
            let J::Num(raw) = wj else {
                return ferr("domain.width must be an integer");
            };
            let Some(w_i) = wj.int() else {
                return kerr(ErrorCode::Overflow, format!("domain.width {raw} exceeds integer range"));
            };
            if w_i > 1024 {
                return Err(Fail::U(format!("domain width {w_i} > 1024 exceeds BigInt ceiling")));
            }
            let w32 = u32::try_from(w_i).map_err(|_| {
                Fail::K(KernelError::new(ErrorCode::WidthMismatch, format!("width {w_i} out of range")))
            })?;
            q_lim = Some(crate::BigInt::signed_limit(w32)?);
        }
    }
    for key in ["nonzero", "certificate", "types", "defs", "decimal", "inverse_witness"] {
        if c.get(key).is_some() {
            return Err(Fail::U(format!("causal compute does not support algebra field '{key}'")));
        }
    }
    let mut cx = new_ctx(c)?;
    cx.q_lim = q_lim;
    for v in cx.env.values() {
        cx.chk_cv(v)?;
    }
    run_lets(&mut cx, c)?;
    for v in cx.env.values() {
        cx.chk_cv(v)?;
    }
    check_expect(&cx, c)
}

pub(super) fn slot_fail(e: common::SlotErr) -> Fail {
    match e {
        common::SlotErr::Kernel(k) => Fail::K(k),
        common::SlotErr::Unsupported(u) => Fail::U(u),
        common::SlotErr::Format(f) => Fail::F(crate::FormatError::new(f)),
    }
}
