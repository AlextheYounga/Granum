use std::collections::BTreeMap;

use super::arithmetic::rpow;
use super::comparisons::{jrat, jshow, same};
use super::eval::Ctx;
use super::live::{legacy_live, Policy};
use super::value::{ferr, kerr, m, pair_list, q, rat_of, show, state_show, Fail, CV, R};
use crate::checker::common::{spec_v011, J};
use crate::library::growth::{self, Dynamics, Grow, GrowInput, GrowInvariants, GrowState};
use crate::library::orders;
use crate::{run, Emit, ErrorCode, KernelError, Order, Process, Rat};

/// The suite's growth process: the library `Grow` plus declared zero-form
/// invariants (`{"zero": expr}`), evaluated with `P`, `k`, `ea`, `eb` bound.
/// The closed list of built-in decidable predicates usable in `holds`.
pub(super) const HOLDS: [&str; 5] =
    ["rel_is_order", "top_maximal", "pasts_unchanged", "natural_rel", "newborn_is_post"];

pub(super) struct SuiteGrow {
    pub(super) g: Grow,
    pub(super) preds: Vec<Pred>,
}

/// An inline predicate invariant (spec §4.1): conjunction of `holds` (boolean
/// expressions), `zero` (= 0) and `nonzero` (≠ 0) parts, evaluated with the
/// state bound as `R` (reflexive relation), `R_prev`, `P` (the order, if `R` is
/// one; else the bare relation, so order functions raise UncertifiedOrder),
/// `k`, `ea`, `eb`. Any evaluation error counts as "does not hold".
pub(super) struct Pred {
    /// `"over": "step"`: a relation between consecutive states; not checked on the start state.
    pub(super) over_step: bool,
    pub(super) holds: Vec<String>,
    pub(super) zero: Vec<String>,
    pub(super) nonzero: Vec<String>,
}

fn state_ctx(s: &GrowState) -> R<Ctx> {
    let mut cx = Ctx { env: BTreeMap::new(), tags: BTreeMap::new(), sym_nonzero: Vec::new(), q_lim: None };
    let r = s.relation()?;
    cx.env.insert("P".into(), Order::order(r.clone()).map(CV::Ord).unwrap_or(CV::Rel(r.clone())));
    cx.env.insert("R".into(), CV::Rel(r));
    cx.env.insert("R_prev".into(), CV::Rel(s.previous().relation()?));
    cx.env.insert("k".into(), q(s.k() as i128));
    cx.env.insert("ea".into(), q(s.ea as i128));
    cx.env.insert("eb".into(), q(s.eb as i128));
    Ok(cx)
}

impl Pred {
    fn holds(&self, s: &GrowState) -> R<bool> {
        let cx = state_ctx(s)?;
        for h in &self.holds {
            if !matches!(cx.eval_str(h)?, CV::B(true)) {
                return Ok(false);
            }
        }
        for z in &self.zero {
            if rat_of(&cx.eval_str(z)?)? != Rat::ZERO {
                return Ok(false);
            }
        }
        for z in &self.nonzero {
            if rat_of(&cx.eval_str(z)?)? == Rat::ZERO {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl Process for SuiteGrow {
    type State = GrowState;
    type Input = GrowInput;
    type Out = growth::GrowOut;
    type Wide = usize;
    fn init(&self) -> GrowState {
        self.g.init()
    }
    fn step(&self, s: GrowState, i: &GrowInput) -> (GrowState, Emit<growth::GrowOut, usize>) {
        self.g.step(s, i)
    }
    fn invariant(&self, s: &GrowState) -> bool {
        let start = s.pasts == self.g.start.pasts;
        self.g.invariant(s) && self.preds.iter().all(|p| (p.over_step && start) || p.holds(s).unwrap_or(false))
    }
    fn precondition(&self, s: &GrowState, i: &GrowInput) -> bool {
        self.g.precondition(s, i)
    }
}

fn dynamics(c: &J) -> R<Option<Dynamics>> {
    let Some(d) = c.get("dynamics") else { return Ok(None) };
    Ok(Some(match d.get("kind").map(J::str) {
        Some("percolation") => {
            let pj = d.get("p").ok_or_else(|| Fail::F(crate::FormatError::new("percolation dynamics missing 'p'")))?;
            let p = jrat(pj).ok_or_else(|| Fail::F(crate::FormatError::new("percolation 'p' must be a rational")))?;
            if p.is_neg() || p > Rat::ONE {
                return kerr(ErrorCode::NotInGrain, format!("percolation probability {p} must lie in [0, 1]"));
            }
            Dynamics::Percolation(p)
        }
        Some("csg") => {
            let tj = d.get("t").ok_or_else(|| Fail::F(crate::FormatError::new("csg dynamics missing 't'")))?;
            let mut ts = Vec::new();
            for x in tj.arr() {
                let t = jrat(x).ok_or_else(|| Fail::F(crate::FormatError::new("csg coupling must be a rational")))?;
                if t.is_neg() {
                    return kerr(ErrorCode::NotInGrain, format!("csg coupling {t} must be non-negative"));
                }
                ts.push(t);
            }
            Dynamics::Csg(ts)
        }
        k => return m(format!("unknown dynamics {k:?}")),
    }))
}

pub(super) fn m_process(c: &J) -> R<()> {
    // Totality of the declared step (spec §5: a step with an unbounded loop is NonTotal).
    let step = c.get("step").unwrap_or(&J::Null);
    let step_name = match step {
        J::Str(s) => s.as_str(),
        J::Obj(_) => {
            if step.get("loop").is_some() && matches!(step.get("bound"), None | Some(J::Null)) {
                return kerr(
                    ErrorCode::NonTotal,
                    format!("step loop {:?} has no declared bound", step.get("loop").map(J::str)),
                );
            }
            step.get("rule").map(J::str).unwrap_or("")
        }
        _ => "",
    };
    let cap = c.get("growth").and_then(|g| g.get("cap")).and_then(J::int).unwrap_or(0) as usize;
    let mut inv = GrowInvariants::default();
    let mut preds: Vec<Pred> = Vec::new();
    let strs = |j: Option<&J>| -> Vec<String> {
        match j {
            Some(J::Str(s)) => vec![s.clone()],
            Some(J::Arr(a)) => a.iter().map(|x| x.str().to_string()).collect(),
            _ => vec![],
        }
    };
    for i in c.get("invariant").map(J::arr).unwrap_or(&[]) {
        match i {
            J::Str(s) => match s.as_str() {
                "order" => inv.order = true,
                "new_maximal" => inv.new_maximal = true,
                "old_unchanged" => inv.old_unchanged = true,
                "natural" => inv.natural = true,
                "W" => inv.w = true,
                // a bare string is the polynomial form `e = 0` (spec §4.1)
                e => preds.push(Pred { over_step: false, holds: vec![], zero: vec![e.to_string()], nonzero: vec![] }),
            },
            J::Obj(_) => {
                // An invariant object is `{predicate, name?, over?, expect_counterexample?}` (§4.1).
                let keys: Vec<&str> = i.obj().iter().map(|(k, _)| k.as_str()).collect();
                let bad: Vec<&str> = keys
                    .iter()
                    .copied()
                    .filter(|k| !["predicate", "name", "over", "expect_counterexample"].contains(k))
                    .collect();
                if !bad.is_empty() || i.get("predicate").is_none() {
                    return ferr(format!(
                        "invariant keys {bad:?} not allowed (use a plain expression string or predicate.zero)"
                    ));
                }
                let body = i.get("predicate").unwrap();
                let over_step = match i.get("over").map(J::str) {
                    None => false,
                    Some("step") => true,
                    Some(o) => return ferr(format!("unknown over = {o:?}")),
                };
                // `holds` names a built-in decidable predicate from a closed list;
                // an unknown name is a format error, never a pass (spec §4.1).
                for h in strs(body.get("holds")) {
                    let name = h.split('(').next().unwrap_or("").trim().to_string();
                    if !HOLDS.contains(&name.as_str()) {
                        return ferr(format!("unknown built-in predicate '{name}' in holds"));
                    }
                    if !over_step && (name == "pasts_unchanged" || h.contains("R_prev")) {
                        return ferr(format!("{h}: a two-state predicate needs over = 'step'"));
                    }
                }
                for k in body.obj().iter().map(|(k, _)| k.as_str()) {
                    if !["holds", "zero", "nonzero"].contains(&k) {
                        return ferr(format!("unsupported predicate part {k:?}"));
                    }
                }
                if !over_step
                    && [body.get("zero"), body.get("nonzero")].iter().flatten().any(|e| jshow(e).contains("R_prev"))
                {
                    return ferr("R_prev used without over = 'step'");
                }
                preds.push(Pred {
                    over_step,
                    holds: strs(body.get("holds")),
                    zero: strs(body.get("zero")),
                    nonzero: strs(body.get("nonzero")),
                });
            }
            _ => return m("bad invariant"),
        }
    }
    let p = SuiteGrow { g: Grow { cap, inv, start: GrowState::empty() }, preds };
    let mk_input = |j: &J| -> R<GrowInput> {
        let xs = |j: &J| -> R<Vec<usize>> {
            let J::Arr(arr) = j else {
                return ferr("growth input must be an array of non-negative integers");
            };
            let mut out = Vec::with_capacity(arr.len());
            for x in arr {
                let xi =
                    x.int().ok_or_else(|| Fail::F(crate::FormatError::new("growth input entry must be an integer")))?;
                let xu = usize::try_from(xi)
                    .map_err(|_| Fail::F(crate::FormatError::new("growth input entry must be >= 0")))?;
                out.push(xu);
            }
            Ok(out)
        };
        Ok(match step_name {
            "grow_stem" => GrowInput::Stem(xs(j)?),
            "grow_select" => GrowInput::Select(xs(j)?),
            "grow_explicit" => GrowInput::Explicit {
                past: xs(j.get("past").unwrap_or(&J::Arr(vec![])))?,
                future: xs(j.get("future").unwrap_or(&J::Arr(vec![])))?,
            },
            s => return m(format!("unknown step {s}")),
        })
    };
    let dyn_ = dynamics(c)?;

    if let Some(r) = c.get("run") {
        let inputs: Vec<GrowInput> = r
            .get("inputs")
            .ok_or_else(|| Fail::F(crate::FormatError::new("run missing required 'inputs'")))?
            .arr()
            .iter()
            .map(mk_input)
            .collect::<R<_>>()?;
        let t = run(&p, &inputs)?;
        if let Some(ex) = r.get("expect") {
            let s = &t.state;
            let o = s.order()?;
            let mut got: Vec<(String, String, bool)> = Vec::new();
            let mut cmp = |k: &str, g: CV| {
                if let Some(w) = ex.get(k) {
                    got.push((k.into(), format!("{} vs {}", show(&g), jshow(w)), same(&g, w)));
                }
            };
            cmp("n", q(s.k() as i128));
            cmp("pairs", pair_list(&orders::pairs(&o)));
            cmp("ea", q(s.ea as i128));
            cmp("eb", q(s.eb as i128));
            if let Some(d) = &dyn_ {
                let mut w = Rat::ONE;
                let mut k = 0u64;
                for e in &t.emitted {
                    if let Emit::Out(out) = e {
                        w = w.mul(growth::transition(d, k, k - out.unrelated, out.m)?)?;
                        k += 1;
                    }
                }
                cmp("weight", CV::Q(w));
            }
            if let Some(want) = ex.get("outputs") {
                let names: Vec<String> = t
                    .emitted
                    .iter()
                    .map(|e| match e {
                        Emit::Out(_) => "Out".to_string(),
                        Emit::Widen(_) => "Widen".to_string(),
                        Emit::Halt(_) => "Halt".to_string(),
                    })
                    .collect();
                let w: Vec<String> = want.arr().iter().map(|x| x.str().to_string()).collect();
                if names != w {
                    return m(format!("outputs: crate = {names:?}, suite = {w:?}"));
                }
            }
            for (k, txt, ok) in got {
                if !ok {
                    return m(format!("{k}: crate {txt} (suite)"));
                }
            }
        }
    }

    if let Some(cert) = c.get("certificate") {
        // `exhaustive` is an object (§4.1); for a growth process `{states_k_max, expect}`.
        // A bare integer is a format error.
        let ex_k = match cert.get("exhaustive") {
            Some(o @ J::Obj(_)) => match o.get("states_k_max").and_then(J::int) {
                Some(k) => Some(k),
                None => return ferr(format!("growth exhaustive needs states_k_max: {}", jshow(o))),
            },
            Some(o) => return ferr(format!("exhaustive must be an object, got {}", jshow(o))),
            None => None,
        };
        if let Some(e_i) = ex_k {
            let e = usize::try_from(e_i)
                .map_err(|_| Fail::F(crate::FormatError::new(format!("states_k_max {e_i} must be >= 0"))))?;
            if e > 8 {
                return kerr(ErrorCode::Overflow, format!("exhaustive states_k_max {e} exceeds cap 8"));
            }
            let (mut states, mut pairs, mut widen) = (0i128, 0i128, 0i128);
            let mut level = vec![p.init()];
            let mut seen: std::collections::BTreeSet<Vec<u64>> = std::collections::BTreeSet::new();
            if !p.invariant(&level[0]) {
                return kerr(ErrorCode::InvariantFails, "initial state");
            }
            for _depth in 0..=e {
                let mut next = Vec::new();
                for s in &level {
                    states += 1;
                    let inputs: Vec<GrowInput> = match step_name {
                        "grow_stem" => {
                            growth::try_stems(s)?.into_iter().map(|m| GrowInput::Stem(growth::mask_list(m))).collect()
                        }
                        "grow_select" => {
                            if s.k() > growth::STEMS_CAP {
                                return kerr(
                                    ErrorCode::Overflow,
                                    format!("grow_select k = {} exceeds cap {}", s.k(), growth::STEMS_CAP),
                                );
                            }
                            (0..(1u64 << s.k())).map(|m| GrowInput::Select(growth::mask_list(m))).collect()
                        }
                        o => return m(format!("exhaustive: unsupported step {o}")),
                    };
                    for i in inputs {
                        if !p.precondition(s, &i) {
                            return kerr(ErrorCode::PreconditionFails, "exhaustive input rejected");
                        }
                        let (t, out) = p.step(s.clone(), &i);
                        match out {
                            Emit::Out(_) => {
                                pairs += 1;
                                if !p.invariant(&t) {
                                    // counterexample: the first state whose successor fails (§4.1)
                                    return Err(Fail::KS(
                                        KernelError::new(
                                            ErrorCode::InvariantFails,
                                            format!("successor of {} fails", state_show(s)),
                                        )
                                        .at_step(t.k() as u64),
                                        s.clone(),
                                    ));
                                }
                                // distinct states only (raw selections can repeat a stem)
                                if t.k() <= e && seen.insert(t.pasts.clone()) {
                                    next.push(t);
                                }
                            }
                            _ => widen += 1,
                        }
                    }
                }
                level = next;
            }
            if let Some(ex) = cert.get("exhaustive").and_then(|x| x.get("expect")) {
                for (k, g) in [("states", states), ("pairs", pairs), ("widen", widen)] {
                    if let Some(w) = ex.get(k).and_then(J::int) {
                        if w != g {
                            return m(format!("exhaustive {k}: crate = {g}, suite = {w}"));
                        }
                    }
                }
            }
        }
    }

    if let Some(me) = c.get("measure") {
        let d = dyn_.clone().ok_or_else(|| Fail::M("measure without dynamics".into()))?;
        let n_i = me
            .get("n")
            .and_then(J::int)
            .ok_or_else(|| Fail::F(crate::FormatError::new("measure missing integer 'n'")))?;
        let n = usize::try_from(n_i)
            .map_err(|_| Fail::F(crate::FormatError::new(format!("measure.n {n_i} must be >= 0"))))?;
        let all = growth::measure(&d, n)?;
        let mut total = Rat::ZERO;
        let mut classes: BTreeMap<u128, Vec<(Order, Rat)>> = BTreeMap::new();
        for (s, pr) in &all {
            total = total.add(*pr)?;
            let o = s.order()?;
            if matches!(me.get("covariant_form"), Some(J::Bool(true))) {
                if let Dynamics::Percolation(pp) = &d {
                    let l = orders::links(&o)?.len() as i128;
                    let rr = orders::pairs(&o).len() as i128;
                    let pairs_max = (n.saturating_mul(n.saturating_sub(1)) / 2) as i128;
                    let f = rpow(*pp, l)?.mul(rpow(Rat::ONE.sub(*pp)?, pairs_max - rr)?)?;
                    if f != *pr {
                        return m(format!("covariant form: P = {pr}, p^L q^(C(n,2)-R) = {f}"));
                    }
                }
            }
            classes.entry(growth::canonical(&o)?).or_default().push((o, *pr));
        }
        if total != Rat::ONE {
            return m(format!("sum rule: total probability {total}"));
        }
        if let Some(ex) = me.get("expect") {
            for (k, g) in [("labelled", all.len()), ("classes", classes.len())] {
                if let Some(w) = ex.get(k).and_then(J::int) {
                    if w != g as i128 {
                        return m(format!("measure {k}: crate = {g}, suite = {w}"));
                    }
                }
            }
        }
        let mut raw = Rat::ZERO;
        for members in classes.values() {
            let p0 = members[0].1;
            if matches!(me.get("covariance"), Some(J::Bool(true))) && members.iter().any(|(_, x)| *x != p0) {
                return m("covariance fails: labellings of one class have different probabilities");
            }
            let w = members.len() as u128;
            let o = &members[0].0;
            if w != orders::n_linext(o)? / orders::aut_count(o)? {
                return m("W ≠ e/|Aut|");
            }
            raw = raw.add(Rat::from_int(orders::n_linext(o)? as i128).mul(p0)?)?;
        }
        if let Some(r) = me.get("raw_linext_sum") {
            if jrat(r) != Some(raw) {
                return m(format!("raw_linext_sum: crate = {raw}, suite = {}", jshow(r)));
            }
        }
        for (name, cl) in me.get("expect_class").map(J::obj).unwrap_or(&[]) {
            let cx = Ctx { env: BTreeMap::new(), tags: BTreeMap::new(), sym_nonzero: Vec::new(), q_lim: None };
            let causet_s = cl
                .get("causet")
                .ok_or_else(|| Fail::F(crate::FormatError::new(format!("expect_class.{name} missing 'causet'"))))?
                .str();
            let o = match cx.eval_str(causet_s)? {
                CV::Ord(o) => o,
                _ => return m("causet is not an order"),
            };
            if o.n() != n {
                return m(format!("class {name}: causet has {} elements, expected {n}", o.n()));
            }
            let members =
                classes.get(&growth::canonical(&o)?).ok_or_else(|| Fail::M(format!("class {name} not grown")))?;
            let pc = members.iter().try_fold(Rat::ZERO, |a, (_, x)| a.add(*x))?;
            let w = members.len() as i128;
            let pj = cl
                .get("P")
                .ok_or_else(|| Fail::F(crate::FormatError::new(format!("expect_class.{name} missing 'P'"))))?;
            let p_ok = Some(pc) == jrat(pj);
            let w_ok = match cl.get("W") {
                Some(wj) => Some(w) == wj.int(),
                None => true,
            };
            if !p_ok || !w_ok {
                let ws = cl.get("W").map(jshow).unwrap_or_else(|| "omitted".to_string());
                return m(format!("class {name}: crate P = {pc}, W = {w}; suite P = {}, W = {ws}", jshow(pj)));
            }
        }
    }

    if let Some(lv) = c.get("live") {
        if !spec_v011() {
            return legacy_live(c, lv, cap, p.g.inv);
        }
        // v0.1.1 §4.1: live{within, zero | predicate, starts, inputs, states_k_max?}
        // (field lists already checked by `closed_objects`).
        let within = match lv.get("within") {
            None | Some(J::Null) => return kerr(ErrorCode::UnboundedLiveness, "live without within"),
            Some(w) => match w.int() {
                Some(w) if w >= 1 => w as usize,
                _ => return ferr(format!("live.within must be an integer >= 1, got {}", jshow(w))),
            },
        };
        let target = match (lv.get("predicate"), lv.get("zero")) {
            (Some(pj), None) => {
                if pj.get("member").is_some() {
                    return m("live: predicate.member is not defined for growth states");
                }
                for h in strs(pj.get("holds")) {
                    let name = h.split('(').next().unwrap_or("").trim().to_string();
                    if !HOLDS.contains(&name.as_str()) {
                        return ferr(format!("unknown built-in predicate '{name}' in holds"));
                    }
                    if h.contains("R_prev") {
                        return ferr(format!("{h}: a two-state predicate is not a liveness target"));
                    }
                }
                Pred {
                    over_step: false,
                    holds: strs(pj.get("holds")),
                    zero: strs(pj.get("zero")),
                    nonzero: strs(pj.get("nonzero")),
                }
            }
            (None, Some(z)) => Pred { over_step: false, holds: vec![], zero: strs(Some(z)), nonzero: vec![] },
            _ => return ferr("live needs exactly one of zero | predicate"),
        };
        let starts: Vec<GrowState> = match lv.get("starts") {
            Some(J::Str(s)) if s == "reachable" => {
                let kmax_i = lv
                    .get("states_k_max")
                    .and_then(J::int)
                    .ok_or_else(|| Fail::F(crate::FormatError::new("starts = 'reachable' requires states_k_max")))?;
                let kmax = usize::try_from(kmax_i)
                    .map_err(|_| Fail::F(crate::FormatError::new(format!("states_k_max {kmax_i} must be >= 0"))))?;
                let mut v = Vec::new();
                for k in 0..=kmax {
                    for s in growth::natural_causets(k)? {
                        v.push(GrowState::from_pasts(s.pasts.clone()));
                    }
                }
                v
            }
            Some(J::Obj(_)) => return m("live.starts box form is for numeric processes, not growth"),
            _ => return ferr("live.starts is required"),
        };
        enum Mode {
            Policy,
            Exists,
            All,
        }
        let mode = match lv.get("inputs") {
            Some(J::Obj(_)) => match lv.get("inputs").and_then(|x| x.get("policy")).map(J::str) {
                Some("gregarious_mod3") => Mode::Policy,
                o => return ferr(format!("unknown input policy {o:?}")),
            },
            Some(J::Str(s)) if s == "exists" => Mode::Exists,
            Some(J::Str(s)) if s == "all" => Mode::All,
            _ => return ferr("live: 'inputs' is required"),
        };
        let g = Grow { cap, inv: p.g.inv, start: GrowState::empty() };
        let input_kind = c.get("input").map(J::str);
        let explicit: Vec<GrowInput> =
            c.get("input_set").map(J::arr).unwrap_or(&[]).iter().map(&mk_input).collect::<R<_>>()?;
        let enumerate = |s: &GrowState| -> R<Vec<GrowInput>> {
            match input_kind {
                Some("stem") => {
                    Ok(growth::try_stems(s)?.into_iter().map(|m| GrowInput::Stem(growth::mask_list(m))).collect())
                }
                Some("selection") => {
                    if s.k() > growth::STEMS_CAP {
                        return kerr(
                            ErrorCode::Overflow,
                            format!("selection k = {} exceeds cap {}", s.k(), growth::STEMS_CAP),
                        );
                    }
                    Ok((0..(1u64 << s.k())).map(|m| GrowInput::Select(growth::mask_list(m))).collect())
                }
                _ => Ok(explicit.clone()),
            }
        };
        let ok_after = |t: &GrowState, e: &Emit<growth::GrowOut, usize>| -> R<bool> {
            Ok(matches!(e, Emit::Out(_)) && target.holds(t)?)
        };
        // finite tree search, depth <= within (§5.3)
        fn search(
            g: &Grow,
            s: &GrowState,
            d: usize,
            all: bool,
            en: &dyn Fn(&GrowState) -> R<Vec<GrowInput>>,
            ok: &dyn Fn(&GrowState, &Emit<growth::GrowOut, usize>) -> R<bool>,
        ) -> R<bool> {
            if d == 0 {
                return Ok(false);
            }
            let ins = en(s)?;
            if ins.is_empty() {
                return Ok(false);
            }
            for i in &ins {
                if !g.precondition(s, i) {
                    return kerr(ErrorCode::PreconditionFails, "enumerated input rejected");
                }
                let (t, e) = g.step(s.clone(), i);
                let good = ok(&t, &e)? || (matches!(e, Emit::Out(_)) && search(g, &t, d - 1, all, en, ok)?);
                if all && !good {
                    return Ok(false);
                }
                if !all && good {
                    return Ok(true);
                }
            }
            Ok(all)
        }
        let mut n_starts = 0i128;
        for s in &starts {
            n_starts += 1;
            let reached = match mode {
                Mode::Policy => {
                    let pol = Policy { g: Grow { cap, inv: p.g.inv, start: s.clone() } };
                    let mut cur = s.clone();
                    let mut hit = false;
                    for _ in 0..within {
                        let (t, e) = pol.step(cur, &());
                        if ok_after(&t, &e)? {
                            hit = true;
                            break;
                        }
                        if !matches!(e, Emit::Out(_)) {
                            break;
                        }
                        cur = t;
                    }
                    hit
                }
                Mode::Exists => search(&g, s, within, false, &enumerate, &ok_after)?,
                Mode::All => search(&g, s, within, true, &enumerate, &ok_after)?,
            };
            if !reached {
                return Err(Fail::KS(
                    KernelError::new(
                        ErrorCode::LivenessFails,
                        format!("start {} misses the target within {within}", state_show(s)),
                    ),
                    s.clone(),
                ));
            }
        }
        if let Some(w) = lv.get("expect_starts").and_then(J::int) {
            if w != n_starts {
                return m(format!("live starts: crate = {n_starts}, suite = {w}"));
            }
        }
    }
    Ok(())
}
