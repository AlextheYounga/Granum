//! Processes (spec §5): `step : S × I → S × (O + Widen + Halt)`.
//!
//! A process is never run to completion; only finite prefixes
//! [`run`]`(P, inputs)` are functions. The runner checks the declared invariant on
//! the initial state and after every step (`InvariantFails`, with the step), and
//! refuses prefixes longer than a declared step bound (`NonTotal`). A step that
//! emits `Widen` or `Halt` ends the prefix (the capped discipline G2: the driver
//! must `lift` to a wider state type and restart).
//!
//! Rust cannot check that `step` terminates or is total; see NOT_ENFORCED.md.

use super::error::{err, CertDetail, ErrorCode, KResult, KernelError};
use super::fp::is_prime;
use super::scalar::{n_limit, N, Z};

/// One step's output: `O + Widen + Halt`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Emit<O, V> {
    /// A regular output.
    Out(O),
    /// The next state would exceed the declared width; carries the offending value.
    Widen(V),
    /// The process stops with a code (e.g. a failed liveness search).
    Halt(ErrorCode),
}

/// A process `Proc[S, I, O]`.
pub trait Process {
    /// State type `S`.
    type State: Clone;
    /// Input type `I` (use `()` for closed processes).
    type Input;
    /// Output type `O`.
    type Out;
    /// Payload of `Widen`.
    type Wide;
    /// Initial state.
    fn init(&self) -> Self::State;
    /// The step function. Must be total and terminating (not checkable by Rust).
    fn step(&self, s: Self::State, i: &Self::Input) -> (Self::State, Emit<Self::Out, Self::Wide>);
    /// Declared invariant on states (default: none). Failure: `InvariantFails`.
    fn invariant(&self, _s: &Self::State) -> bool {
        true
    }
    /// Declared precondition on an input in a state (default: none). Failure:
    /// `PreconditionFails` — a bad *input*, distinct from a bad *state*.
    fn precondition(&self, _s: &Self::State, _i: &Self::Input) -> bool {
        true
    }
    /// Declared maximum prefix length (default: unbounded prefix lengths allowed,
    /// each prefix still finite).
    fn step_bound(&self) -> Option<u64> {
        None
    }
}

/// A finite prefix of a run.
#[derive(Debug, Clone)]
pub struct Trace<S, O, V> {
    /// State after the last executed step.
    pub state: S,
    /// One emission per executed step.
    pub emitted: Vec<Emit<O, V>>,
    /// `Some(t)` if step `t` (1-based) emitted `Widen`/`Halt` and ended the prefix.
    pub stopped_at: Option<u64>,
}

/// `run(P, n, inputs)` with `n = inputs.len()`.
#[allow(clippy::type_complexity)]
pub fn run<P: Process>(p: &P, inputs: &[P::Input]) -> KResult<Trace<P::State, P::Out, P::Wide>> {
    let n = u64::try_from(inputs.len()).map_err(|_| KernelError::new(ErrorCode::NonTotal, "prefix too long"))?;
    if let Some(b) = p.step_bound() {
        if n > b {
            return err(ErrorCode::NonTotal, format!("requested {n} steps, declared bound {b}"));
        }
    }
    let mut s = p.init();
    if !p.invariant(&s) {
        return Err(KernelError::new(ErrorCode::InvariantFails, "initial state").at_step(0));
    }
    let mut emitted = Vec::new();
    let mut t: u64 = 0;
    for i in inputs {
        t = t.saturating_add(1); // ≤ n
        if !p.precondition(&s, i) {
            return Err(KernelError::new(ErrorCode::PreconditionFails, "input rejected by the step precondition").at_step(t));
        }
        let (s2, e) = p.step(s, i);
        s = s2;
        if !p.invariant(&s) {
            return Err(KernelError::new(ErrorCode::InvariantFails, "after step").at_step(t));
        }
        let stop = !matches!(e, Emit::Out(_));
        emitted.push(e);
        if stop {
            return Ok(Trace { state: s, emitted, stopped_at: Some(t) });
        }
    }
    Ok(Trace { state: s, emitted, stopped_at: None })
}

/// Monitor a bounded-liveness claim "ψ holds within `bound` steps" on one
/// finite prefix. A claim without a bound is `UnboundedLiveness`; ψ not reached
/// within the bound is `LivenessFails`. (Per spec §5.3 a runtime monitor is a
/// *test*, not a certificate; certificates are e.g. [`BertrandCert`].)
pub fn bounded_live<P: Process>(
    p: &P,
    bound: Option<u64>,
    inputs: &[P::Input],
    psi: impl Fn(&P::State, &Emit<P::Out, P::Wide>) -> bool,
) -> KResult<u64> {
    let Some(b) = bound else {
        return err(ErrorCode::UnboundedLiveness, "liveness claim has no declared bound");
    };
    let mut s = p.init();
    let mut t: u64 = 0;
    for i in inputs {
        if t >= b {
            break;
        }
        t = t.saturating_add(1);
        if !p.precondition(&s, i) {
            return Err(KernelError::new(ErrorCode::PreconditionFails, "input rejected").at_step(t));
        }
        let (s2, e) = p.step(s, i);
        s = s2;
        if psi(&s, &e) {
            return Ok(t);
        }
        if !matches!(e, Emit::Out(_)) {
            break;
        }
    }
    Err(KernelError::new(ErrorCode::LivenessFails, format!("ψ not reached within {b} steps")).at_step(t))
}

/// A checked Bertrand chain (spec example 5): `2 = q₀ < q₁ < … < q_k`, each
/// prime, `q_{i+1} < 2·q_i`, and `q_k ≥ 2^w`. It certifies bounded liveness for
/// every `p ∈ [2, 2^w)`: some prime lies in `(p, 2p)`, because for
/// `p ∈ [q_i, q_{i+1})` we have `p < q_{i+1} < 2q_i ≤ 2p`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BertrandCert {
    w: u32,
}

impl BertrandCert {
    /// Check the chain for width `w`; any failure is `CertificateInvalid`.
    pub fn check(chain: &[u64], w: u32) -> KResult<BertrandCert> {
        let bad = |m: String| err(ErrorCode::CertificateInvalid(CertDetail::Witness), m);
        if chain.first() != Some(&2) {
            return bad("chain must start at 2".into());
        }
        for &q in chain {
            if !is_prime(q) {
                return bad(format!("{q} is not prime"));
            }
        }
        for pair in chain.windows(2) {
            if let [a, b] = pair {
                if !(a < b && u128::from(*b) < u128::from(*a).saturating_mul(2)) {
                    return bad(format!("need {a} < {b} < 2·{a}"));
                }
            }
        }
        let top = n_limit(w)?; // 2^w − 1
        match chain.last() {
            Some(&last) if u128::from(last) > top => Ok(BertrandCert { w }),
            _ => bad(format!("last element must be ≥ 2^{w}")),
        }
    }

    /// The certified width.
    pub fn width(&self) -> u32 {
        self.w
    }
}

/// The spec's chain for `w = 16`.
pub const BERTRAND_CHAIN_16: [u64; 18] =
    [2, 3, 5, 7, 13, 23, 43, 83, 163, 317, 631, 1259, 2503, 4999, 9973, 19937, 39869, 79699];

/// Next-prime generator (spec example 5), capped discipline on `N[w]`.
/// `step(p)`: the first prime `q ∈ (p, 2p)`; none → `Halt(LivenessFails)`;
/// `q ≥ 2^w` → `Widen(q)` with the state unchanged; else `(q, Out(q))`.
/// Construction requires a [`BertrandCert`] for the state width, so `Halt` is
/// certified unreachable on the state range.
#[derive(Debug, Clone)]
pub struct Primes {
    cert: BertrandCert,
    start: N,
}

impl Primes {
    /// Start at 2.
    pub fn new(cert: BertrandCert) -> KResult<Primes> {
        Primes::starting_at(cert, 2)
    }

    /// Start at a given prime that fits the width.
    pub fn starting_at(cert: BertrandCert, p: u64) -> KResult<Primes> {
        let start = N::count(u128::from(p), cert.w)?;
        if !is_prime(p) {
            return err(ErrorCode::InvariantFails, format!("{p} is not prime"));
        }
        Ok(Primes { cert, start })
    }
}

impl Process for Primes {
    type State = N;
    type Input = ();
    type Out = N;
    type Wide = u128;

    fn init(&self) -> N {
        self.start.clone()
    }

    fn step(&self, s: N, _i: &()) -> (N, Emit<N, u128>) {
        let p = s.value();
        let upper = p.saturating_mul(2); // search p+1 .. 2p−1: a fold with < p iterations
        let mut q = p.saturating_add(1);
        while q < upper {
            if u64::try_from(q).map(is_prime).unwrap_or(false) {
                return match N::count(q, self.cert.w) {
                    Ok(next) => {
                        let out = N::count(q, self.cert.w.saturating_add(1)).unwrap_or_else(|_| next.clone());
                        (next, Emit::Out(out))
                    }
                    Err(_) => (s, Emit::Widen(q)),
                };
            }
            q = q.saturating_add(1);
        }
        (s, Emit::Halt(ErrorCode::LivenessFails))
    }

    fn invariant(&self, s: &N) -> bool {
        u64::try_from(s.value()).map(is_prime).unwrap_or(false)
    }
}

/// A declared state invariant (spec §5.1): either a list of exact expressions
/// in the state that must all equal 0, or a decidable predicate on a finite
/// state. Use it from [`Process::invariant`] via [`Invariant::holds`].
pub enum Invariant<S> {
    /// Every expression evaluates to 0 (an evaluation error, e.g. `Overflow`, is
    /// propagated, never treated as "holds").
    Zero(Vec<fn(&S) -> KResult<Z>>),
    /// A decidable (total, terminating) predicate on the finite state.
    Pred(fn(&S) -> bool),
}

impl<S> Invariant<S> {
    /// Does the invariant hold in `s`?
    pub fn holds(&self, s: &S) -> KResult<bool> {
        match self {
            Invariant::Zero(es) => {
                for e in es {
                    if e(s)?.value() != 0 {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Invariant::Pred(p) => Ok(p(s)),
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic, clippy::indexing_slicing)]
mod tests {
    use super::*;

    #[test]
    fn invariant_forms() {
        // State (a, b) with a declared conserved quantity a + b − 10 = 0.
        let zero: Invariant<(i128, i128)> = Invariant::Zero(vec![|s| Z::lit(s.0 + s.1 - 10)]);
        assert!(zero.holds(&(3, 7)).unwrap());
        assert!(!zero.holds(&(3, 8)).unwrap());
        let pred: Invariant<Vec<u8>> = Invariant::Pred(|s| s.windows(2).all(|w| w[0] <= w[1]));
        assert!(pred.holds(&vec![1, 2, 2, 5]).unwrap());
        assert!(!pred.holds(&vec![3, 1]).unwrap());
        let ovf: Invariant<u8> = Invariant::Zero(vec![|_| Z::lit(i128::MIN)]);
        assert_eq!(ovf.holds(&0).unwrap_err().code, ErrorCode::Overflow);
    }

    fn cert16() -> BertrandCert {
        BertrandCert::check(&BERTRAND_CHAIN_16, 16).unwrap()
    }

    #[test]
    fn bertrand_certificate() {
        assert_eq!(cert16().width(), 16);
        assert_eq!(BertrandCert::check(&BERTRAND_CHAIN_16, 17).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Witness));
        assert_eq!(BertrandCert::check(&[2, 3, 7], 2).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Witness)); // 7 ≥ 2·3
        assert_eq!(BertrandCert::check(&[2, 4], 1).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Witness));
    }

    #[test]
    fn primes_prefix() {
        let p = Primes::new(cert16()).unwrap();
        let t = run(&p, &[(); 6]).unwrap();
        let outs: Vec<u128> = t
            .emitted
            .iter()
            .map(|e| match e {
                Emit::Out(n) => n.value(),
                _ => panic!("unexpected {e:?}"),
            })
            .collect();
        assert_eq!(outs, vec![3, 5, 7, 11, 13, 17]);
        assert_eq!(t.stopped_at, None);
        assert_eq!(t.state.value(), 17);
    }

    /// Spec example 5: at p = 65521 the step finds 65537 ≥ 2^16 and emits Widen, never wraps.
    #[test]
    fn primes_widen_at_cap() {
        let p = Primes::starting_at(cert16(), 65521).unwrap();
        let t = run(&p, &[(); 3]).unwrap();
        assert!(matches!(t.emitted.as_slice(), [Emit::Widen(65537)]));
        assert_eq!(t.stopped_at, Some(1));
        assert_eq!(t.state.value(), 65521);
        assert_eq!(Primes::starting_at(cert16(), 65536).unwrap_err().code, ErrorCode::Overflow);
        assert_eq!(Primes::starting_at(cert16(), 9).unwrap_err().code, ErrorCode::InvariantFails);
    }

    struct Bad;
    impl Process for Bad {
        type State = u8;
        type Input = ();
        type Out = ();
        type Wide = ();
        fn init(&self) -> u8 {
            0
        }
        fn step(&self, s: u8, _: &()) -> (u8, Emit<(), ()>) {
            (s.saturating_add(1), Emit::Out(()))
        }
        fn invariant(&self, s: &u8) -> bool {
            *s < 3
        }
        fn step_bound(&self) -> Option<u64> {
            Some(5)
        }
    }

    struct Picky;
    impl Process for Picky {
        type State = u8;
        type Input = u8;
        type Out = ();
        type Wide = ();
        fn init(&self) -> u8 {
            0
        }
        fn step(&self, s: u8, i: &u8) -> (u8, Emit<(), ()>) {
            (s.saturating_add(*i), Emit::Out(()))
        }
        fn precondition(&self, _: &u8, i: &u8) -> bool {
            *i <= 2
        }
    }

    #[test]
    fn precondition_and_liveness() {
        let e = run(&Picky, &[1, 2, 5]).unwrap_err();
        assert_eq!((e.code, e.step), (ErrorCode::PreconditionFails, Some(3)));
        assert_eq!(bounded_live(&Picky, Some(3), &[1, 1, 1, 1], |s, _| *s == 3).unwrap(), 3);
        assert_eq!(bounded_live(&Picky, Some(2), &[1, 1, 1, 1], |s, _| *s == 3).unwrap_err().code, ErrorCode::LivenessFails);
        assert_eq!(bounded_live(&Picky, None, &[1], |_, _| true).unwrap_err().code, ErrorCode::UnboundedLiveness);
    }

    #[test]
    fn invariant_and_bound_enforced() {
        let e = run(&Bad, &[(); 5]).unwrap_err();
        assert_eq!((e.code, e.step), (ErrorCode::InvariantFails, Some(3)));
        assert_eq!(run(&Bad, &[(); 6]).unwrap_err().code, ErrorCode::NonTotal);
        assert_eq!(run(&Bad, &[(); 2]).unwrap().state, 2);
    }
}
