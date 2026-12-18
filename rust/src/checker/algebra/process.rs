use std::collections::BTreeMap;
use std::rc::Rc;

use super::compute::with_domain;
use super::exhaustive::proc_exhaustive;
use super::live::proc_live;
use crate::checker::common::{E, J};
use crate::library::mpoly;
use crate::{run, Emit, ErrorCode, ExactField, FormatError, Fp, KernelError, Process};

use super::domains::{Dom, QW};
use super::eval::{eval, lit_value, parse_expr_alg, Ev};
use super::symbolic_domain::{SymCtx, SymQ};
use super::value::{mismatch, same, scalar, show, Fail, R, V};

/// A suite process as a kernel `Process`: state = values of the state variables;
/// each step emits the new state, or `Halt(code)` if the step raised a kernel
/// error (the runner reports it at that step, like the suite's `expect_at_step`).
/// A numeric process over a runner domain: state `vars`, optional inputs
/// (`input` names), polynomial step, `pre_zero` preconditions.
pub(super) struct GProc<'a, F: Dom> {
    pub(super) c: &'a F::Ctx,
    pub(super) vars: Vec<String>,
    pub(super) inames: Vec<String>,
    pub(super) init: Vec<F>,
    pub(super) step: Vec<E>,
    pub(super) pre: Vec<E>,
    pub(super) last_error: &'a std::cell::RefCell<Option<KernelError>>,
}

impl<F: Dom> GProc<'_, F> {
    pub(super) fn env(&self, s: &[F], i: &[F]) -> BTreeMap<String, V<F>> {
        self.vars
            .iter()
            .cloned()
            .zip(s.iter().cloned().map(V::S))
            .chain(self.inames.iter().cloned().zip(i.iter().cloned().map(V::S)))
            .collect()
    }
}

impl<F: Dom> Process for GProc<'_, F> {
    type State = Vec<F>;
    type Input = Vec<F>;
    type Out = Vec<F>;
    type Wide = ();
    fn init(&self) -> Vec<F> {
        self.init.clone()
    }
    fn precondition(&self, s: &Vec<F>, i: &Vec<F>) -> bool {
        let env = self.env(s, i);
        let ev = Ev { c: self.c, env: &env };
        self.pre.iter().all(|e| matches!(ev.ev(e).and_then(|v| scalar(&v)), Ok(x) if x.is_zero()))
    }
    fn step(&self, s: Vec<F>, i: &Vec<F>) -> (Vec<F>, Emit<Vec<F>, ()>) {
        let env = self.env(&s, i);
        let ev = Ev { c: self.c, env: &env };
        let mut next = Vec::new();
        for e in &self.step {
            match ev.ev(e).and_then(|v| scalar(&v)) {
                Ok(x) => next.push(x),
                Err(Fail::Kernel(k)) => {
                    let code = k.code;
                    *self.last_error.borrow_mut() = Some(k);
                    return (s, Emit::Halt(code));
                }
                Err(_) => return (s, Emit::Halt(ErrorCode::NonTotal)),
            }
        }
        (next.clone(), Emit::Out(next))
    }
}

pub(super) fn names(j: Option<&J>) -> Vec<String> {
    j.map(J::arr).unwrap_or(&[]).iter().map(|v| v.str().to_string()).collect()
}

pub(super) fn exprs(j: Option<&J>) -> R<Vec<E>> {
    j.map(J::arr).unwrap_or(&[]).iter().map(|v| parse_expr_alg(v.str())).collect()
}

pub(super) fn gproc<'a, F: Dom>(
    ctx: &'a F::Ctx,
    c: &J,
    cell: &'a std::cell::RefCell<Option<KernelError>>,
) -> R<GProc<'a, F>> {
    let vars = names(c.get("state"));
    let mut env: BTreeMap<String, V<F>> = BTreeMap::new();
    let mut init = Vec::new();
    for v in &vars {
        let x = match c.get("init").and_then(|i| i.get(v)) {
            Some(J::Str(s)) => scalar(&eval(ctx, &env, s)?)?,
            Some(other) => F::lit(ctx, other)?,
            None => F::from_int(ctx, 0)?,
        };
        env.insert(v.clone(), V::S(x.clone()));
        init.push(x);
    }
    let step_obj = c.get("step").ok_or_else(|| Fail::Format(FormatError::new("process: missing required 'step'")))?;
    let step = vars
        .iter()
        .map(|v| {
            let expr_s = step_obj
                .get(v)
                .ok_or_else(|| Fail::Format(FormatError::new(format!("process.step: missing variable '{v}'"))))?
                .str();
            parse_expr_alg(expr_s)
        })
        .collect::<R<_>>()?;
    Ok(GProc {
        c: ctx,
        vars,
        inames: names(c.get("input")),
        init,
        step,
        pre: exprs(c.get("pre_zero"))?,
        last_error: cell,
    })
}

/// `run{steps, inputs, expect_states}` in the run domain. Returns the states as
/// literal strings (for re-reading in the claim domain).
pub(super) fn proc_run<F: Dom>(ctx: &F::Ctx, c: &J, runj: &J) -> R<Vec<Vec<String>>> {
    let cell = std::cell::RefCell::new(None);
    let p = gproc::<F>(ctx, c, &cell)?;
    let steps_i = runj
        .get("steps")
        .and_then(J::int)
        .ok_or_else(|| Fail::Format(FormatError::new("process.run: missing integer 'steps'")))?;
    let steps = usize::try_from(steps_i)
        .map_err(|_| Fail::Format(FormatError::new(format!("process.run: invalid steps {steps_i}"))))?;
    let inputs: Vec<Vec<F>> = match runj.get("inputs") {
        Some(J::Arr(xs)) => {
            if xs.len() != steps {
                return Err(Fail::Format(FormatError::new(format!(
                    "process.run: steps ({steps}) != inputs.len() ({})",
                    xs.len()
                ))));
            }
            xs.iter()
                .map(|o| {
                    p.inames
                        .iter()
                        .map(|n| {
                            let v = o.get(n).ok_or_else(|| {
                                Fail::Format(FormatError::new(format!("process.run: input missing '{n}'")))
                            })?;
                            Ok(F::lit(ctx, v)?)
                        })
                        .collect::<R<Vec<F>>>()
                })
                .collect::<R<_>>()?
        }
        Some(_) => return Err(Fail::Format(FormatError::new("process.run: 'inputs' must be an array"))),
        None => vec![vec![]; steps],
    };
    let trace = run(&p, &inputs)?;
    if let (Some(t), Some(Emit::Halt(_))) = (trace.stopped_at, trace.emitted.last()) {
        let e = cell.borrow_mut().take().unwrap_or_else(|| KernelError::new(ErrorCode::NonTotal, "halt"));
        return Err(Fail::Kernel(e.at_step(t)));
    }
    let mut states = vec![p.init.clone()];
    for e in &trace.emitted {
        if let Emit::Out(s) = e {
            states.push(s.clone());
        }
    }
    if let Some(exp) = runj.get("expect_states") {
        for (k, want) in exp.obj() {
            let n: usize =
                k.parse().map_err(|_| Fail::Format(FormatError::new(format!("invalid expect_states index '{k}'"))))?;
            let st = states.get(n).ok_or_else(|| {
                Fail::Format(FormatError::new(format!("expect_states index {n} out of range (len {})", states.len())))
            })?;
            let senv = p.env(st, &[]);
            for (var, v) in want.obj() {
                let w = match v {
                    J::Str(s) => eval(ctx, &senv, s)?,
                    other => lit_value(ctx, other)?,
                };
                let Some(actual) = senv.get(var) else {
                    return Err(Fail::Format(FormatError::new(format!(
                        "expect_states names unknown state var '{var}'"
                    ))));
                };
                if !same(actual, &w) {
                    return mismatch(format!("state {var} at step {n} = {}, expected {}", show(actual), show(&w)));
                }
            }
        }
    }
    Ok(states
        .iter()
        .map(|s| s.iter().map(|x| x.to_int().map_or_else(|| x.to_string(), |n| n.to_string())).collect())
        .collect())
}

/// `conserved` / `base_value` on every run state, read in the claim domain.
pub(super) fn proc_conserved<G: Dom>(ctx: &G::Ctx, c: &J, states: &[Vec<String>]) -> R<()> {
    let (Some(cons), Some(base)) = (c.get("conserved"), c.get("base_value")) else { return Ok(()) };
    let vars = names(c.get("state"));
    let env_of = |s: &Vec<String>| -> R<BTreeMap<String, V<G>>> {
        vars.iter().zip(s).map(|(v, x)| Ok((v.clone(), V::S(G::lit(ctx, &J::Str(x.clone()))?)))).collect()
    };
    let b = scalar(&eval(ctx, &env_of(&states[0])?, base.str())?)?;
    for (n, s) in states.iter().enumerate() {
        let v = scalar(&eval(ctx, &env_of(s)?, cons.str())?)?;
        if !v.eq_exact(&b) {
            return Err(KernelError::new(ErrorCode::InvariantFails, format!("conserved quantity changed at step {n}"))
                .at_step(n as u64)
                .into());
        }
    }
    Ok(())
}

/// `certificate.inductive` for a `conserved` quantity, symbolically over Q:
/// `C(step(s, i)) − C(s) ≡ Σ m_k · pre_k` (pre_multipliers), else InvariantFails.
pub(super) fn proc_inductive(c: &J) -> R<()> {
    let Some(cons) = c.get("conserved") else {
        return Err(Fail::Unsupported("inductive certificate without conserved".into()));
    };
    let ctx = Rc::new(SymCtx { hyps: vec![], certs: vec![] });
    let vars = names(c.get("state"));
    let all: Vec<String> = vars.iter().cloned().chain(names(c.get("input"))).collect();
    let mut env: BTreeMap<String, V<SymQ>> = BTreeMap::new();
    for (i, v) in all.iter().enumerate() {
        env.insert(v.clone(), V::S(SymQ { f: mpoly::RatFn::poly(mpoly::Poly::var(&(), i)?)?, c: ctx.clone() }));
    }
    let before = scalar(&eval(&ctx, &env, cons.str())?)?;
    let mut next = env.clone();
    let step_obj = c.get("step").ok_or_else(|| Fail::Format(FormatError::new("process: missing required 'step'")))?;
    for v in &vars {
        let sv =
            step_obj.get(v).ok_or_else(|| Fail::Format(FormatError::new(format!("process.step missing '{v}'"))))?.str();
        next.insert(v.clone(), eval(&ctx, &env, sv)?);
    }
    let after = scalar(&eval(&ctx, &next, cons.str())?)?;
    let mut rhs = SymQ::from_int(&ctx, 0)?;
    for pm in c.get("certificate").and_then(|x| x.get("pre_multipliers")).map(J::arr).unwrap_or(&[]) {
        let pair = pm.arr();
        if pair.len() != 2 {
            return Err(Fail::Format(FormatError::new("pre_multipliers item must be a [mult, pre_zero] pair")));
        }
        let m = scalar(&eval(&ctx, &env, pair[0].str())?)?;
        let pre = pair[1].str();
        if !c.get("pre_zero").map(J::arr).unwrap_or(&[]).iter().any(|p| p.str() == pre) {
            return Err(Fail::Format(FormatError::new(format!(
                "pre_multipliers names {pre:?}, which is not a pre_zero entry"
            ))));
        }
        rhs = rhs.add(&m.mul(&scalar(&eval(&ctx, &env, pre)?)?)?)?;
    }
    match mpoly::identity(&after.sub(&before)?.f, &rhs.f) {
        Ok(()) => Ok(()),
        Err(e) => Err(KernelError::new(ErrorCode::InvariantFails, format!("not inductive: {}", e.detail)).into()),
    }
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
