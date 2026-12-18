use super::domains::Dom;
use super::eval::Ev;
use super::process::{exprs, gproc};
use super::value::{mismatch, scalar, Fail, R};
use crate::checker::common::J;
use crate::kernel::error::KResult;
use crate::{Emit, ErrorCode, FormatError, KernelError, Process};

pub(super) fn box_points(ranges: &J) -> R<(Vec<String>, Vec<Vec<i128>>)> {
    let J::Obj(kv) = ranges else {
        return Err(Fail::Format(FormatError::new("ranges must be a JSON object")));
    };
    let mut names = Vec::new();
    let mut pts: Vec<Vec<i128>> = vec![vec![]];
    for (k, v) in kv {
        names.push(k.clone());
        let pair = v.arr();
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new(format!("range for '{k}' must be [lo, hi]"))));
        }
        let Some(lo) = pair[0].int() else {
            return Err(Fail::Format(FormatError::new(format!("range lo for '{k}' must be an integer"))));
        };
        let Some(hi) = pair[1].int() else {
            return Err(Fail::Format(FormatError::new(format!("range hi for '{k}' must be an integer"))));
        };
        pts = pts
            .into_iter()
            .flat_map(|p| {
                (lo..=hi).map(move |x| {
                    let mut q = p.clone();
                    q.push(x);
                    q
                })
            })
            .collect();
    }
    Ok((names, pts))
}

/// Predicate invariant `{predicate: {member | zero | nonzero}, name?}` checked
/// on a state-box `exhaustive{domain, ranges, expect{states, satisfying}}`:
/// the start satisfies it and every satisfying state's successor does.
pub(super) fn proc_exhaustive<F: Dom>(ctx: &F::Ctx, c: &J, ex: &J) -> R<()> {
    let cell = std::cell::RefCell::new(None);
    let p = gproc::<F>(ctx, c, &cell)?;
    let inv = match c
        .get("invariant")
        .ok_or_else(|| Fail::Format(FormatError::new("process: missing required 'invariant'")))?
    {
        // a list (v0.2 always uses one); this runner checks one predicate invariant
        J::Arr(xs) if xs.len() == 1 => &xs[0],
        J::Arr(_) => return Err(Fail::Unsupported("several invariants on a state-box exhaustive".into())),
        one => one,
    };
    let body =
        inv.get("predicate").ok_or_else(|| Fail::Format(FormatError::new("invariant object needs predicate")))?;
    for (k, _) in body.obj() {
        if !["member", "zero", "nonzero"].contains(&k.as_str()) {
            return Err(Fail::Format(FormatError::new(format!("unknown predicate part {k:?}"))));
        }
    }
    let member: Option<Vec<Vec<F>>> = match body.get("member") {
        Some(m) => Some(
            m.arr()
                .iter()
                .map(|pt| pt.arr().iter().map(|x| Ok(F::lit(ctx, x)?)).collect::<R<Vec<F>>>())
                .collect::<R<_>>()?,
        ),
        None => None,
    };
    let (zero, nonzero) = (exprs(body.get("zero"))?, exprs(body.get("nonzero"))?);
    let holds = |s: &[F]| -> R<bool> {
        if let Some(m) = &member {
            if !m.iter().any(|pt| pt.len() == s.len() && pt.iter().zip(s).all(|(a, b)| a.eq_exact(b))) {
                return Ok(false);
            }
        }
        let env = p.env(s, &[]);
        let ev = Ev { c: ctx, env: &env };
        for e in &zero {
            if !scalar(&ev.ev(e)?)?.is_zero() {
                return Ok(false);
            }
        }
        for e in &nonzero {
            if scalar(&ev.ev(e)?)?.is_zero() {
                return Ok(false);
            }
        }
        Ok(true)
    };
    if !holds(&p.init)? {
        return Err(KernelError::new(ErrorCode::InvariantFails, "start state").at_step(0).into());
    }
    let ranges = ex.get("ranges").ok_or_else(|| Fail::Format(FormatError::new("state-box exhaustive needs ranges")))?;
    let (rn, pts) = box_points(ranges)?;
    if rn != p.vars {
        return Err(Fail::Format(FormatError::new("exhaustive.ranges must name the state variables in order")));
    }
    let (mut states, mut sat) = (0i128, 0i128);
    for pt in &pts {
        let s: Vec<F> = pt.iter().map(|&x| F::from_int(ctx, x)).collect::<KResult<_>>()?;
        states += 1;
        if !holds(&s)? {
            continue;
        }
        sat += 1;
        let (t, e) = p.step(s.clone(), &vec![]);
        if !matches!(e, Emit::Out(_)) || !holds(&t)? {
            let mut k =
                KernelError::new(ErrorCode::InvariantFails, format!("successor of {pt:?} leaves the invariant"));
            k.counterexample = Some(pt.clone());
            return Err(k.into());
        }
    }
    if let Some(exp) = ex.get("expect") {
        for (k, g) in [("states", states), ("satisfying", sat)] {
            if let Some(w) = exp.get(k).and_then(J::int) {
                if w != g {
                    return mismatch(format!("exhaustive {k}: crate = {g}, suite = {w}"));
                }
            }
        }
    }
    Ok(())
}
