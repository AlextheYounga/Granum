//! Sparse multivariate polynomials and rational functions over an exact field,
//! plus the three certificate checkers that use them: `identity`, `sos` and
//! `grid` (spec §4.1–4.2). Library layer: the spec lists "sparse polynomials over
//! Q and F_p" in the trusted base, but this crate keeps the kernel minimal and puts
//! them here; the checkers are small enough to audit.
//!
//! * Monomials are dense exponent vectors with trailing zeros trimmed, ordered
//!   lexicographically (`x0 > x1 > …`), which is a monomial order, so exact
//!   division by the leading term terminates.
//! * A [`RatFn`] is `num/den` with `den ≢ 0`; equality is cross-multiplication
//!   (`a·d = c·b`), exactly the spec's identity rule. No gcd is taken.
//! * Failures: a false identity is `IdentityFails`; inside an SOS certificate
//!   bad weights / multiplier are `CertificateInvalid[sos]` and a false
//!   certificate identity is `CertificateInvalid[ident]`; a grid counterexample
//!   or count mismatch is `CertificateInvalid[grid]`.

mod grid;
mod nz;
mod poly;
mod ratfn;
mod sos;

pub use grid::{grid_check, GridCounts, GridPoint};
pub use nz::{nz_derive, FactorCert, NzDomain, Positive};
pub use poly::{Mono, Poly};
pub use ratfn::{identity, residue, RatFn};
pub use sos::{sos_check, Sos, SosCert};

use crate::kernel::error::{ErrorCode, KResult, KernelError};
use crate::kernel::scalar::{IsZero, NonZero};

fn nz<T: IsZero>(x: T) -> KResult<NonZero<T>> {
    NonZero::new(x).ok_or_else(|| KernelError::new(ErrorCode::DivisionByZero, "zero divisor"))
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::indexing_slicing, clippy::arithmetic_side_effects)]
mod tests {
    use super::*;
    use crate::kernel::error::CertDetail;
    use crate::library::field::ExactField;
    use crate::library::rat::Rat;

    type P = RatFn<Rat>;
    fn v(i: usize) -> P {
        RatFn::poly(Poly::var(&(), i).unwrap()).unwrap()
    }
    fn k(n: i128) -> P {
        P::from_int(&(), n).unwrap()
    }
    fn sq(p: &P) -> P {
        p.mul(p).unwrap()
    }

    #[test]
    fn polynomial_identities() {
        let (x, y) = (v(0), v(1));
        // (x+y)^2 = x^2 + 2xy + y^2
        let l = sq(&x.add(&y).unwrap());
        let r = sq(&x).add(&k(2).mul(&x).unwrap().mul(&y).unwrap()).unwrap().add(&sq(&y)).unwrap();
        identity(&l, &r).unwrap();
        // blue² = red² + green²
        let b = sq(&x).add(&sq(&y)).unwrap();
        let rd = sq(&x).sub(&sq(&y)).unwrap();
        let g = k(2).mul(&x).unwrap().mul(&y).unwrap();
        identity(&sq(&b), &sq(&rd).add(&sq(&g)).unwrap()).unwrap();
        // x/y + 1 = (x+y)/y, via cross-multiplication
        let q = x.div(&NonZero::new(y.clone()).unwrap()).unwrap();
        identity(&q.add(&k(1)).unwrap(), &x.add(&y).unwrap().div(&NonZero::new(y.clone()).unwrap()).unwrap()).unwrap();
        assert_eq!(identity(&sq(&x), &sq(&y)).unwrap_err().code, ErrorCode::IdentityFails);
        // exact division and its failure
        let xy = x.mul(&y).unwrap();
        assert!(xy.num().exact_div(x.num()).unwrap().unwrap().eq_poly(y.num()).unwrap());
        assert!(x.num().exact_div(y.num()).unwrap().is_none());
    }

    fn qb(a: &P, b: &P) -> P {
        sq(a).add(&sq(b)).unwrap()
    }

    fn declared() -> Vec<P> {
        vec![qb(&v(0), &v(1)), qb(&v(2), &v(3))]
    }

    fn blue_spread_cert(weight: i128, wrong: bool) -> (P, SosCert<Rat>) {
        // m·s = (u1v2 − u2v1)², m = (u1v1)²+(u1v2)²+(u2v1)²+(u2v2)²
        let (u1, u2, v1, v2) = (v(0), v(1), v(2), v(3));
        let m_parts = [u1.mul(&v1).unwrap(), u1.mul(&v2).unwrap(), u2.mul(&v1).unwrap(), u2.mul(&v2).unwrap()];
        let m = m_parts.iter().fold(k(0), |a, p| a.add(&sq(p)).unwrap());
        let dot = u1.mul(&v1).unwrap().add(&u2.mul(&v2).unwrap()).unwrap();
        let s = k(1).sub(&sq(&dot).div(&NonZero::new(m.clone()).unwrap()).unwrap()).unwrap();
        let cross = if wrong {
            u1.mul(&v2).unwrap().add(&u2.mul(&v1).unwrap()).unwrap()
        } else {
            u1.mul(&v2).unwrap().sub(&u2.mul(&v1).unwrap()).unwrap()
        };
        let one = Rat::ONE;
        let cert = SosCert {
            multiplier: m,
            multiplier_sos: Some(Sos { terms: m_parts.iter().map(|p| (one, p.clone())).collect() }),
            squares: Sos { terms: vec![(Rat::from_int(weight), cross)] },
            constraints: vec![],
            uses_hypotheses: vec![qb(&u1, &u2), qb(&v1, &v2)],
        };
        (s, cert)
    }

    #[test]
    fn sos_accepts_blue_spread() {
        let (s, cert) = blue_spread_cert(1, false);
        sos_check(&s, &cert, &declared(), &[]).unwrap();
    }

    #[test]
    fn sos_tag_on_bad_weight_or_multiplier() {
        let sos = ErrorCode::CertificateInvalid(CertDetail::Sos);
        let (s, cert) = blue_spread_cert(-1, false);
        assert_eq!(sos_check(&s, &cert, &declared(), &[]).unwrap_err().code, sos);
        let (s, mut cert) = blue_spread_cert(1, false);
        cert.multiplier_sos = None; // non-constant multiplier with no SOS form
        assert_eq!(sos_check(&s, &cert, &declared(), &[]).unwrap_err().code, sos);
        let (s, mut cert) = blue_spread_cert(1, false);
        cert.multiplier = cert.multiplier.add(&k(1)).unwrap(); // m ≠ stated SOS
        assert_eq!(sos_check(&s, &cert, &declared(), &[]).unwrap_err().code, sos);
        assert_eq!(sos.to_string(), "CertificateInvalid[sos]");
    }

    #[test]
    fn sos_uses_hypotheses_rule() {
        let sos = ErrorCode::CertificateInvalid(CertDetail::Sos);
        // m = Q_b(u)·Q_b(v) has no constant term: uses_hypotheses is required ...
        let (s, mut cert) = blue_spread_cert(1, false);
        cert.uses_hypotheses.clear();
        assert_eq!(sos_check(&s, &cert, &declared(), &[]).unwrap_err().code, sos);
        // ... and every entry must be a declared nonzero hypothesis.
        let (s, mut cert) = blue_spread_cert(1, false);
        cert.uses_hypotheses = vec![v(0)];
        assert_eq!(sos_check(&s, &cert, &declared(), &[]).unwrap_err().code, sos);
        // A multiplier with a positive constant term needs none: x² + 1 ≥ 0 via m = 1.
        let x = v(0);
        let cert = SosCert {
            multiplier: k(1),
            multiplier_sos: None,
            squares: Sos { terms: vec![(Rat::ONE, x.clone()), (Rat::ONE, k(1))] },
            constraints: vec![],
            uses_hypotheses: vec![],
        };
        sos_check(&sq(&x).add(&k(1)).unwrap(), &cert, &[], &[]).unwrap();
    }

    #[test]
    fn nonzero_derivations_and_zero_divisors() {
        let p = |r: P| r.num().clone();
        let (x, y) = (v(0), v(1));
        let hx = p(sq(&x).add(&k(1)).unwrap()); // x²+1
        let hy = p(sq(&y).add(&k(1)).unwrap()); // y²+1
        let hyps = vec![hx.clone(), hy.clone()];
        // rule 2 (up to a constant) and rule 3 (product) over Q
        nz_derive(&hx.scale(&Rat::from_int(-3)).unwrap(), NzDomain::Q, &hyps, &[]).unwrap();
        nz_derive(&hx.mul(&hy).unwrap(), NzDomain::Q, &hyps, &[]).unwrap();
        assert_eq!(nz_derive(&p(x.clone()), NzDomain::Q, &hyps, &[]).unwrap_err().code, ErrorCode::DivisionByZero);
        // rule 6: h = x·y declared nonzero, certificate h = x · y multiplied out
        let h = p(x.mul(&y).unwrap());
        let cert = FactorCert { hyp: h.clone(), c: Rat::ONE, factors: vec![p(x.clone()), p(y.clone())] };
        nz_derive(&p(x.clone()), NzDomain::Z, std::slice::from_ref(&h), &[cert]).unwrap();
        let bad = FactorCert { hyp: h.clone(), c: Rat::ONE, factors: vec![p(x.clone()), p(x.clone())] };
        // with a constant: 2·x·y declared, certificate c = 2, factors [x, y]
        let h2 = h.scale(&Rat::from_int(2)).unwrap();
        let c2 = FactorCert { hyp: h2.clone(), c: Rat::from_int(2), factors: vec![p(x.clone()), p(y.clone())] };
        nz_derive(&p(y.clone()), NzDomain::Q, std::slice::from_ref(&h2), &[c2]).unwrap();
        assert_eq!(
            nz_derive(&p(x.clone()), NzDomain::Z, std::slice::from_ref(&h), &[bad]).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::Witness)
        );
        // In Z/6 (zero divisors: 2·3 = 0) neither the factor rule nor the product
        // rule licenses division, and zero-divisor multiples (2, 2·hx, 6) are refused.
        let cert6 = FactorCert { hyp: h.clone(), c: Rat::ONE, factors: vec![p(x.clone()), p(y.clone())] };
        assert_eq!(
            nz_derive(&p(x.clone()), NzDomain::ZMod(6), std::slice::from_ref(&h), &[cert6]).unwrap_err().code,
            ErrorCode::DivisionByZero
        );
        assert_eq!(
            nz_derive(&hx.mul(&hy).unwrap(), NzDomain::ZMod(6), &hyps, &[]).unwrap_err().code,
            ErrorCode::DivisionByZero
        );
        assert_eq!(
            nz_derive(&Poly::constant(Rat::from_int(2)), NzDomain::ZMod(6), &[], &[]).unwrap_err().code,
            ErrorCode::DivisionByZero
        );
        assert_eq!(
            nz_derive(&Poly::constant(Rat::from_int(6)), NzDomain::ZMod(6), &[], &[]).unwrap_err().code,
            ErrorCode::DivisionByZero
        );
        assert_eq!(
            nz_derive(&hx.scale(&Rat::from_int(2)).unwrap(), NzDomain::ZMod(6), &hyps, &[]).unwrap_err().code,
            ErrorCode::DivisionByZero
        );
        nz_derive(&hx, NzDomain::ZMod(6), &hyps, &[]).unwrap(); // unit multiple (1) still applies
        nz_derive(&hx.scale(&Rat::from_int(5)).unwrap(), NzDomain::ZMod(6), &hyps, &[]).unwrap(); // 5 is a unit mod 6
                                                                                                  // rule 6 with a computed factorization (no certificate): x | x·y, multiplied out
        nz_derive(&p(x.clone()), NzDomain::Q, std::slice::from_ref(&h), &[]).unwrap();
        assert_eq!(
            nz_derive(&p(x.clone()), NzDomain::ZMod(6), std::slice::from_ref(&h), &[]).unwrap_err().code,
            ErrorCode::DivisionByZero
        );
        assert!(NzDomain::Fp(7).integral() && !NzDomain::ZMod(6).integral() && !NzDomain::Fp(6).integral());
    }

    #[test]
    fn ident_tag_on_false_certificate_identity() {
        let (s, cert) = blue_spread_cert(1, true);
        let e = sos_check(&s, &cert, &declared(), &[]).unwrap_err();
        assert_eq!(e.code, ErrorCode::CertificateInvalid(CertDetail::Ident));
        assert_eq!(e.code.to_string(), "CertificateInvalid[ident]");
    }

    #[test]
    fn grid_counts_and_grid_tag() {
        // IN-04-style: 0 ≤ s_b(u,v) ≤ 1 for u, v ∈ [-1,1]², skipping null vectors.
        let f = |p: &[i128]| -> KResult<GridPoint> {
            let (a, b, c, d) = (p[0], p[1], p[2], p[3]);
            let (qu, qv) = (a * a + b * b, c * c + d * d);
            if qu == 0 || qv == 0 {
                return Ok(GridPoint::Skip);
            }
            let cross = a * d - b * c;
            let s = Rat::ratio(cross * cross, qu * qv)?;
            Ok(GridPoint::Checked(s >= Rat::ZERO && s <= Rat::ONE))
        };
        let box4 = [(-1, 1); 4];
        let got = grid_check(&box4, GridCounts { checked: 64, skipped: 17 }, f).unwrap();
        assert_eq!(got.checked + got.skipped, 81);
        let grid = ErrorCode::CertificateInvalid(CertDetail::Grid);
        assert_eq!(grid_check(&box4, GridCounts { checked: 63, skipped: 18 }, f).unwrap_err().code, grid);
        // First failing point, in declared range order (last coordinate fastest).
        let neg = |p: &[i128]| Ok(GridPoint::Checked(p[0] + p[1] >= 0));
        let e = grid_check(&[(-2, 2), (0, 3)], GridCounts { checked: 20, skipped: 0 }, neg).unwrap_err();
        assert_eq!(e.code, grid);
        assert_eq!(e.counterexample, Some(vec![-2, 0]));
        assert_eq!(grid.to_string(), "CertificateInvalid[grid]");
    }

    #[test]
    fn nz_derive_rejects_zero_hypothesis() {
        let x = Poly::<Rat>::var(&(), 0).unwrap();
        let z = Poly::<Rat>::zero(&());
        assert_eq!(nz_derive(&x, NzDomain::Q, &[z], &[]).unwrap_err().code, ErrorCode::DivisionByZero);
    }

    #[test]
    fn sos_rejects_vanishing_multiplier_and_unrelated_hypotheses() {
        let x = RatFn::poly(Poly::<Rat>::var(&(), 0).unwrap()).unwrap();
        let a = RatFn::poly(Poly::<Rat>::var(&(), 1).unwrap()).unwrap();
        let one = RatFn::from_int(&(), 1).unwrap();
        let xm1 = x.sub(&one).unwrap();
        let m = xm1.mul(&xm1).unwrap(); // (x - 1)^2 = x^2 - 2x + 1 (constant term +1, but vanishes at x = 1)
        let target = one.div(&NonZero::new(m.clone()).unwrap()).unwrap();

        let cert_uncond = SosCert {
            multiplier: m.clone(),
            multiplier_sos: Some(Sos { terms: vec![(Rat::from_int(1), xm1.clone())] }),
            squares: Sos { terms: vec![(Rat::from_int(1), one.clone())] },
            constraints: vec![],
            uses_hypotheses: vec![],
        };
        assert_eq!(
            sos_check(&target, &cert_uncond, &[], &[]).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::Sos)
        );

        let cert_unrel = SosCert {
            multiplier: m.clone(),
            multiplier_sos: Some(Sos { terms: vec![(Rat::from_int(1), xm1.clone())] }),
            squares: Sos { terms: vec![(Rat::from_int(1), one.clone())] },
            constraints: vec![],
            uses_hypotheses: vec![a.clone()],
        };
        assert_eq!(
            sos_check(&target, &cert_unrel, &[a], &[]).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::Sos)
        );

        let cert_ok = SosCert {
            multiplier: m,
            multiplier_sos: Some(Sos { terms: vec![(Rat::from_int(1), xm1.clone())] }),
            squares: Sos { terms: vec![(Rat::from_int(1), one)] },
            constraints: vec![],
            uses_hypotheses: vec![xm1.clone()],
        };
        assert!(sos_check(&target, &cert_ok, &[xm1], &[]).is_ok());
    }
}
