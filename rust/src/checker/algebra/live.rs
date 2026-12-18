use super::domains::Dom;
use super::eval::Ev;
use super::exhaustive::box_points;
use super::process::{exprs, gproc, GProc};
use super::value::{mismatch, scalar, Fail, R, V};
use crate::checker::common::J;
use crate::kernel::error::KResult;
use crate::{Emit, ErrorCode, FormatError, KernelError, Process};

/// `live{within, zero, starts{ranges, where_zero}, domain, expect_starts, inputs?}`
/// (spec §4.1 / §5.3): from every start in the box with all `where_zero` = 0,
/// all `zero` expressions (start values as `x0`, …) vanish at some step
/// `1 ≤ n ≤ within`. Missing `within` is UnboundedLiveness; failure LivenessFails.
pub(super) fn proc_live<F: Dom>(ctx: &F::Ctx, c: &J, lv: &J) -> R<()> {
    let cell = std::cell::RefCell::new(None);
    let p = gproc::<F>(ctx, c, &cell)?;
    let within = match lv.get("within") {
        None | Some(J::Null) => {
            return Err(KernelError::new(ErrorCode::UnboundedLiveness, "live without within").into())
        }
        Some(w) => match w.int() {
            Some(w) if w >= 1 => w as usize,
            _ => return Err(Fail::Format(FormatError::new("live.within must be an integer >= 1"))),
        },
    };
    if lv.get("predicate").is_some() {
        return Err(Fail::Unsupported("live.predicate target for a numeric process".into()));
    }
    // inputs: omitted (closed process: one path), "all" / "exists" (finite tree
    // search over input_set, depth <= within), or {policy} (none defined for
    // numeric processes).
    let mode = match lv.get("inputs") {
        None => None,
        Some(J::Str(m)) if m == "all" => Some(true),
        Some(J::Str(m)) if m == "exists" => Some(false),
        Some(j) => return Err(Fail::Unsupported(format!("live.inputs = {j:?} for a numeric process"))),
    };
    let alphabet: Vec<Vec<F>> = match c.get("input_set") {
        Some(is) => {
            let rj = is.get("ranges").ok_or_else(|| Fail::Format(FormatError::new("input_set missing 'ranges'")))?;
            let (inn, ipts) = box_points(rj)?;
            if inn != p.inames {
                return Err(Fail::Format(FormatError::new("input_set.ranges must name the input variables in order")));
            }
            let iwz = exprs(is.get("where_zero"))?;
            let mut out = Vec::new();
            for pt in ipts {
                let i: Vec<F> = pt.iter().map(|&x| F::from_int(ctx, x)).collect::<KResult<_>>()?;
                let env = p.env(&[], &i);
                let ev = Ev { c: ctx, env: &env };
                let mut ok = true;
                for e in &iwz {
                    ok &= scalar(&ev.ev(e)?)?.is_zero();
                }
                if ok {
                    out.push(i);
                }
            }
            out
        }
        None => vec![vec![]],
    };
    let zero = exprs(lv.get("zero"))?;
    let starts = lv.get("starts").ok_or_else(|| Fail::Format(FormatError::new("live: 'starts' is required")))?;
    let srj = starts.get("ranges").ok_or_else(|| Fail::Format(FormatError::new("live.starts missing 'ranges'")))?;
    let (rn, pts) = box_points(srj)?;
    if rn != p.vars {
        return Err(Fail::Format(FormatError::new("live.starts.ranges must name the state variables in order")));
    }
    let wz = exprs(starts.get("where_zero"))?;
    let at_target = |s: &[F], s0: &[F]| -> R<bool> {
        let mut env = p.env(s, &[]);
        for (v, x) in p.vars.iter().zip(s0) {
            env.insert(format!("{v}0"), V::S(x.clone()));
        }
        let ev = Ev { c: ctx, env: &env };
        for e in &zero {
            if !scalar(&ev.ev(e)?)?.is_zero() {
                return Ok(false);
            }
        }
        Ok(true)
    };
    // depth-first search; `all` = every path, else some path, reaches the target
    fn search<F: Dom>(
        p: &GProc<'_, F>,
        s: &[F],
        s0: &[F],
        d: usize,
        all: bool,
        alphabet: &[Vec<F>],
        at: &dyn Fn(&[F], &[F]) -> R<bool>,
    ) -> R<bool> {
        if d == 0 {
            return Ok(false);
        }
        let mut any = false;
        for i in alphabet {
            let sv = s.to_vec();
            if !p.precondition(&sv, i) {
                continue;
            }
            any = true;
            let (t, e) = p.step(sv, i);
            if !matches!(e, Emit::Out(_)) {
                return Err(p
                    .last_error
                    .borrow_mut()
                    .take()
                    .unwrap_or_else(|| KernelError::new(ErrorCode::NonTotal, "halt"))
                    .into());
            }
            let good = at(&t, s0)? || search(p, &t, s0, d - 1, all, alphabet, at)?;
            if all && !good {
                return Ok(false);
            }
            if !all && good {
                return Ok(true);
            }
        }
        Ok(all && any)
    }
    let mut n_starts = 0i128;
    for pt in &pts {
        let s0: Vec<F> = pt.iter().map(|&x| F::from_int(ctx, x)).collect::<KResult<_>>()?;
        let env0 = p.env(&s0, &[]);
        let ev0 = Ev { c: ctx, env: &env0 };
        let mut ok = true;
        for e in &wz {
            ok &= scalar(&ev0.ev(e)?)?.is_zero();
        }
        if !ok {
            continue;
        }
        n_starts += 1;
        let reached = search(&p, &s0, &s0, within, mode.unwrap_or(true), &alphabet, &at_target)?;
        if !reached {
            let mut k = KernelError::new(
                ErrorCode::LivenessFails,
                format!("start {pt:?} does not reach the target within {within}"),
            );
            k.counterexample = Some(pt.clone());
            return Err(k.into());
        }
    }
    if let Some(w) = lv.get("expect_starts").and_then(J::int) {
        if w != n_starts {
            return mismatch(format!("live starts: crate = {n_starts}, suite = {w}"));
        }
    }
    Ok(())
}
