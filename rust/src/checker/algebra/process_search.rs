use crate::checker::common::J;
use crate::kernel::error::KResult;
use crate::{Emit, ErrorCode, FormatError, Fp, KernelError, Process};

use super::compute::with_domain;
use super::domains::{Dom, QW};
use super::eval::Ev;
use super::process::{exprs, gproc, proc_conserved, proc_inductive, proc_run, GProc};
use super::value::{mismatch, scalar, Fail, R, V};

fn box_points(ranges: &J) -> R<(Vec<String>, Vec<Vec<i128>>)> {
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
fn proc_exhaustive<F: Dom>(ctx: &F::Ctx, c: &J, ex: &J) -> R<()> {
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

/// `live{within, zero, starts{ranges, where_zero}, domain, expect_starts, inputs?}`
/// (spec §4.1 / §5.3): from every start in the box with all `where_zero` = 0,
/// all `zero` expressions (start values as `x0`, …) vanish at some step
/// `1 ≤ n ≤ within`. Missing `within` is UnboundedLiveness; failure LivenessFails.
fn proc_live<F: Dom>(ctx: &F::Ctx, c: &J, lv: &J) -> R<()> {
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

pub(super) fn m_process(c: &J) -> R<bool> {
    if c.get("run").and_then(|r| r.get("symbolic")).is_some() {
        return Err(Fail::Unsupported("symbolic process run".into()));
    }
    if c.get("certificate").and_then(|x| x.get("inductive")).is_some_and(|j| matches!(j, J::Bool(true))) {
        proc_inductive(c)?;
    }
    if let Some(ex) = c.get("certificate").and_then(|x| x.get("exhaustive")) {
        with_domain(ex.get("domain"), |q| proc_exhaustive::<QW>(&q, c, ex), |f| proc_exhaustive::<Fp>(&f, c, ex))?;
    } else if c.get("invariant").is_some() {
        return Err(Fail::Unsupported("process.invariant without an exhaustive certificate".into()));
    }
    if let Some(runj) = c.get("run") {
        let states = with_domain(runj.get("domain"), |q| proc_run::<QW>(&q, c, runj), |f| proc_run::<Fp>(&f, c, runj))?;
        let cd = runj.get("claim_domain").or_else(|| runj.get("domain"));
        with_domain(cd, |q| proc_conserved::<QW>(&q, c, &states), |f| proc_conserved::<Fp>(&f, c, &states))?;
    }
    if let Some(lv) = c.get("live") {
        with_domain(lv.get("domain"), |q| proc_live::<QW>(&q, c, lv), |f| proc_live::<Fp>(&f, c, lv))?;
    }
    Ok(true)
}
