use crate::kernel::error::{cert_err, err, CertDetail, ErrorCode, KResult};
use crate::library::field::ExactField;

use super::Poly;

/// The ring a nonzero derivation is made in (spec §3.3). Rules 3 (products) and
/// 6 (factors of a declared nonzero value) are sound only without zero divisors:
/// Z, Q, F_p and polynomial rings over them. In `Z/m` with `m` composite they are
/// refused (e.g. `2·3 = 0` in Z/6), and only rules 1–2 apply.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NzDomain {
    /// The integers (or Z[vars]).
    Z,
    /// The rationals (or Q[vars] / Q(vars)).
    Q,
    /// A prime field F_p (or F_p[vars]); the modulus must be prime.
    Fp(u64),
    /// Z/m for a composite m: has zero divisors.
    ZMod(u64),
}

impl NzDomain {
    /// No zero divisors? (`Fp(p)` re-checks primality; `ZMod(m)` is integral only if m is prime.)
    pub fn integral(self) -> bool {
        match self {
            NzDomain::Z | NzDomain::Q => true,
            NzDomain::Fp(p) | NzDomain::ZMod(p) => crate::kernel::fp::is_prime(p),
        }
    }
}

/// A factorization certificate `h = c · f_1 · … · f_k` for a declared nonzero
/// `h` (rule 6; suite `certificate.factorization = [{of, c, factors}]`, a
/// repeated factor listed again). The checker multiplies it out exactly.
pub struct FactorCert<F: ExactField> {
    /// The declared nonzero hypothesis (`of`).
    pub hyp: Poly<F>,
    /// The constant `c` (nonzero).
    pub c: F,
    /// Its claimed factors.
    pub factors: Vec<Poly<F>>,
}

/// Derive `e ≠ 0` from (1) nonzero constants, (2) declared hypotheses (up to a
/// nonzero constant factor), (3) products, by exact trial division by
/// hypotheses, and (6) factors listed in a checked [`FactorCert`]. Rules 3 and 6
/// need an integral domain (`dom.integral()`); otherwise they are not used.
/// No derivation is `DivisionByZero`; a factor certificate that does not multiply
/// out to its hypothesis is `CertificateInvalid[witness]` (the factorization is
/// the supplied witness of an existential claim).
pub fn nz_derive<F: ExactField>(e: &Poly<F>, dom: NzDomain, hyps: &[Poly<F>], certs: &[FactorCert<F>]) -> KResult<()> {
    if e.is_zero_poly() {
        return err(ErrorCode::DivisionByZero, "divisor is identically zero");
    }
    if hyps.iter().any(Poly::is_zero_poly) {
        return err(ErrorCode::DivisionByZero, "nonzero hypothesis is identically zero");
    }
    let integral = dom.integral();
    let mut known: Vec<Poly<F>> = hyps.to_vec();
    if integral {
        for c in certs {
            if !hyps.iter().any(|h| h.eq_poly(&c.hyp).unwrap_or(false)) {
                return err(ErrorCode::DivisionByZero, "factor certificate for an undeclared hypothesis");
            }
            let prod = c.factors.iter().try_fold(Poly::constant(c.c.clone()), |a, f| a.mul(f))?;
            if !prod.eq_poly(&c.hyp)? {
                return cert_err(CertDetail::Witness, "factorization does not multiply out to the hypothesis");
            }
            known.extend(c.factors.iter().cloned());
        }
    }
    let const_unit = |c: F| -> bool {
        match dom {
            NzDomain::ZMod(m) => c.is_unit_mod(m),
            _ => !c.is_zero(),
        }
    };
    let mut cur = e.clone();
    // Each pass divides out one known nonzero factor, so degree strictly drops
    // (or we stop): at most `terms·degree` passes; bounded by a fuel counter.
    let mut fuel: u32 = 4096;
    loop {
        if cur.as_constant().is_some_and(&const_unit) {
            return Ok(());
        }
        // rule 2: cur is a unit-constant multiple of a known nonzero value
        for h in &known {
            if let Some(q) = cur.exact_div(h)? {
                if q.as_constant().is_some_and(&const_unit) {
                    return Ok(());
                }
            }
        }
        if !integral {
            break;
        }
        // rule 6 with a computed (untrusted) factorization: cur divides a known
        // nonzero h, h = cur · q; trusted only after multiplying it out.
        for h in &known {
            if let Some(q) = h.exact_div(&cur)? {
                if cur.mul(&q)?.eq_poly(h)? {
                    return Ok(());
                }
            }
        }
        // rule 3: cur = h · q with h known nonzero; continue with q
        let mut next = None;
        for h in &known {
            if h.as_constant().is_some() {
                continue;
            }
            if let Some(q) = cur.exact_div(h)? {
                next = Some(q);
                break;
            }
        }
        match (next, fuel.checked_sub(1)) {
            (Some(q), Some(f)) => {
                cur = q;
                fuel = f;
            }
            _ => break,
        }
    }
    err(ErrorCode::DivisionByZero, "divisor has no nonzero derivation from the declared hypotheses")
}

/// Is `x > 0`? (For SOS weights; the caller supplies the order of its field.)
pub trait Positive {
    /// `x > 0`.
    fn positive(&self) -> bool;
}

impl Positive for crate::library::rat::Rat {
    fn positive(&self) -> bool {
        self.is_pos()
    }
}
