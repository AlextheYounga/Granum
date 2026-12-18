//! Prime-generator process and Bertrand-chain liveness certificate (spec example 5).
//!
//! Lives in the library layer rather than the trusted kernel: built entirely on
//! [`crate::kernel::process::Process`], [`crate::kernel::fp::is_prime`], and [`N`].

use crate::kernel::error::{err, CertDetail, ErrorCode, KResult};
use crate::kernel::fp::is_prime;
use crate::kernel::process::{Emit, Process};
use crate::kernel::scalar::{n_limit, N};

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

#[cfg(test)]
#[allow(clippy::indexing_slicing)]
mod tests {
    use super::*;
    use crate::kernel::process::run;

    fn cert16() -> BertrandCert {
        BertrandCert::check(&BERTRAND_CHAIN_16, 16).unwrap()
    }

    #[test]
    fn bertrand_certificate() {
        assert_eq!(cert16().width(), 16);
        assert_eq!(
            BertrandCert::check(&BERTRAND_CHAIN_16, 17).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::Witness)
        );
        assert_eq!(
            BertrandCert::check(&[2, 3, 7], 2).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::Witness)
        ); // 7 ≥ 2·3
        assert_eq!(
            BertrandCert::check(&[2, 4], 1).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::Witness)
        );
    }

    #[test]
    fn primes_prefix_and_widen() {
        let p = Primes::new(cert16()).unwrap();
        let tr = run(&p, &[(); 10]).unwrap();
        let got: Vec<u128> = tr
            .emitted
            .iter()
            .map(|e| match e {
                Emit::Out(n) => n.value(),
                _ => panic!("unexpected"),
            })
            .collect();
        assert_eq!(got, vec![3, 5, 7, 11, 13, 17, 19, 23, 29, 31]);
        assert_eq!(tr.stopped_at, None);

        // From the largest 16-bit prime 65521, the next prime is 65537 → Widen.
        let p = Primes::starting_at(cert16(), 65521).unwrap();
        let tr = run(&p, &[(); 5]).unwrap();
        assert_eq!(tr.stopped_at, Some(1));
        assert!(matches!(tr.emitted.as_slice(), [Emit::Widen(65537)]));
        assert_eq!(tr.state.value(), 65521); // state unchanged on Widen
        assert_eq!(Primes::starting_at(cert16(), 65536).unwrap_err().code, ErrorCode::Overflow);
        assert_eq!(Primes::starting_at(cert16(), 9).unwrap_err().code, ErrorCode::InvariantFails);
    }
}
