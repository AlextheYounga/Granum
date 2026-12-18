use std::collections::BTreeMap;

use super::comparisons::{check_est, jrat, jshow, same};
use super::eval::Ctx;
use super::value::{ferr, intern_tag, kerr, m, show, undetermined, Fail, CV, R};
use crate::checker::common::J;
use crate::{ErrorCode, KernelError};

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
