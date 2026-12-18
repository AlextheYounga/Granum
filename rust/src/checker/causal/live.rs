use super::comparisons::jshow;
use super::process::SuiteGrow;
use super::value::{ferr, m, R};
use crate::checker::common::J;
use crate::kernel::process::bounded_live;
use crate::library::growth::{self, Grow, GrowInput, GrowInvariants, GrowState};
use crate::{Emit, Process};

thread_local! {
    /// Entries checked through the documented legacy `live` mapping.
    static LEGACY_LIVE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Frozen v0.1 run only (`GRANUM_SPEC=0.1`): legacy `live{psi, B, policy,
/// states_k_max, expect_checked}`, mapped explicitly as documented in
/// NOT_ENFORCED.md ("legacy live"). Under v0.1.1 these keys are format errors.
pub(super) fn legacy_live(c: &J, lv: &J, cap: usize, inv: GrowInvariants) -> R<()> {
    let _ = c;
    let p = SuiteGrow { g: Grow { cap, inv, start: GrowState::empty() }, preds: vec![] };

    // Spec v0.1 §4.1 defines `live{within, zero, starts}` (numeric state boxes).
    // Growth entries use the legacy shape `live{psi, B, policy,
    // states_k_max, expect_checked}`. This runner maps it
    // explicitly (NOT_ENFORCED.md, "legacy live"): B -> within, psi -> one of a
    // closed list of growth predicates, policy -> a closed list of input
    // policies, states_k_max -> starts = every natural causet with k <= K0.
    // Any other key or name is a FormatError.
    let keys: Vec<&str> = lv.obj().iter().map(|(k, _)| k.as_str()).collect();
    if keys.iter().any(|k| ["within", "zero", "starts"].contains(k)) {
        return ferr("spec-form live{within, zero, starts} is defined for numeric state boxes, not growth processes");
    }
    if let Some(k) = keys.iter().find(|k| !["psi", "B", "policy", "states_k_max", "expect_checked"].contains(k)) {
        return ferr(format!("unknown live key {k:?}"));
    }
    LEGACY_LIVE.with(|n| n.set(n.get() + 1));
    let bound = match lv.get("B") {
        None | Some(J::Null) => None,
        Some(b) => match b.int() {
            Some(b) if b >= 1 => Some(b as u64),
            _ => return ferr(format!("live.B must be an integer >= 1 or null, got {}", jshow(b))),
        },
    };
    let kmax = match lv.get("states_k_max").and_then(J::int) {
        Some(k) if (0..=7).contains(&k) => k as usize,
        Some(k) => return ferr(format!("legacy live states_k_max = {k} out of range 0..=7")),
        None => return ferr("legacy live needs states_k_max (the start set)"),
    };
    if bound.is_some_and(|b| b > 1000) {
        return ferr("legacy live bound B exceeds 1000");
    }
    match lv.get("psi").map(J::str) {
        Some("newborn is a post" | "newborn is a post (eventually)") => {}
        o => return ferr(format!("unknown liveness predicate psi = {o:?}")),
    }
    if lv.get("policy").map(J::str) != Some("gregarious_mod3") {
        return ferr(format!("unknown liveness policy {:?}", lv.get("policy").map(J::str)));
    }
    let mut checked = 0i128;
    for k in 0..=kmax {
        for s in growth::natural_causets(k)? {
            let pol = Policy { g: Grow { cap, inv: p.g.inv, start: GrowState::from_pasts(s.pasts.clone()) } };
            let steps = vec![(); bound.unwrap_or(0) as usize];
            bounded_live(&pol, bound, &steps, |t: &GrowState, e| {
                matches!(e, Emit::Out(_)) && t.pasts.last().is_some_and(|last| *last == (1u64 << (t.k() - 1)) - 1)
            })?;
            checked += 1;
        }
    }
    if let Some(w) = lv.get("expect_checked").and_then(J::int) {
        if w != checked {
            return m(format!("liveness: crate checked {checked}, suite {w}"));
        }
    }
    Ok(())
}

/// Closed process: input chosen by the policy "all elements if |C| ≡ 2 (mod 3), else ∅".
pub(super) struct Policy {
    pub(super) g: Grow,
}

pub(super) fn legacy_live_count() -> usize {
    LEGACY_LIVE.with(std::cell::Cell::get)
}

impl Process for Policy {
    type State = GrowState;
    type Input = ();
    type Out = growth::GrowOut;
    type Wide = usize;
    fn init(&self) -> GrowState {
        self.g.init()
    }
    fn step(&self, s: GrowState, _: &()) -> (GrowState, Emit<growth::GrowOut, usize>) {
        let k = s.k();
        let stem = if k % 3 == 2 { (0..k).collect() } else { Vec::new() };
        self.g.step(s, &GrowInput::Stem(stem))
    }
}
