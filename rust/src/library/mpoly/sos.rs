use std::fmt;

use crate::kernel::error::{cert_err, CertDetail, KResult};
use crate::kernel::scalar::IsZero;
use crate::library::field::ExactField;

use super::nonzero::{nz_derive, NzDomain};
use super::{residue, Poly, RatFn};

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

/// A weighted sum of squares `Σ c_i s_i²`, every `c_i > 0`.
pub struct Sos<F: ExactField> {
    /// `(c_i, s_i)` pairs.
    pub terms: Vec<(F, RatFn<F>)>,
}

impl<F: ExactField + Positive> Sos<F> {
    /// Its value; a weight `≤ 0` is `CertificateInvalid[sos]`.
    pub fn value(&self, ctx: &F::Ctx) -> KResult<RatFn<F>> {
        let mut tot = RatFn::from_int(ctx, 0)?;
        for (c, s) in &self.terms {
            if !c.positive() {
                return cert_err(CertDetail::Sos, "non-positive SOS weight");
            }
            tot = tot.add(&RatFn::poly(Poly::constant(c.clone()))?.mul(&s.mul(s)?)?)?;
        }
        Ok(tot)
    }
}

/// An SOS certificate for `f ≥ 0` (on `{g_j ≥ 0}`):
/// `m·f ≡ Σ c_i s_i² + Σ_j g_j·σ_j`.
pub struct SosCert<F: ExactField> {
    /// The multiplier `m` (`1` if none).
    pub multiplier: RatFn<F>,
    /// The SOS form of `m`, required unless `m` is a positive constant.
    pub multiplier_sos: Option<Sos<F>>,
    /// The squares.
    pub squares: Sos<F>,
    /// Constraints `(g_j, σ_j)`.
    pub constraints: Vec<(RatFn<F>, Sos<F>)>,
    /// The declared `nonzero` hypotheses the certificate depends on (spec §4.1
    /// `uses_hypotheses`). Required (non-empty) when the multiplier has no positive
    /// constant term; each entry must be one of the claim's `nonzero` hypotheses.
    pub uses_hypotheses: Vec<RatFn<F>>,
}

/// Does `cert` certify `m ≥ c > 0` unconditionally via an explicit positive constant
/// square in `multiplier_sos` (or `m` itself being a positive constant when `multiplier_sos`
/// is `None`)? Checking only the expanded constant coefficient of `m` is unsound because
/// `(x - 1)² = x² - 2x + 1` has constant term `+1` yet vanishes at `x = 1`.
fn has_explicit_positive_constant<F: ExactField + Positive>(cert: &SosCert<F>) -> bool {
    match &cert.multiplier_sos {
        Some(ms) => ms
            .terms
            .iter()
            .any(|(c, s)| c.positive() && s.as_poly().and_then(Poly::as_constant).is_some_and(|k| !k.is_zero())),
        None => cert.multiplier.as_poly().and_then(Poly::as_constant).is_some_and(|c| c.positive()),
    }
}

/// `sos`: check `cert` proves `target ≥ 0` under `declared_nonzero` and `declared_nonneg`.
/// Weights / multiplier / undeclared constraint / undeclared pole problems are
/// `CertificateInvalid[sos]`; a false certificate identity is `CertificateInvalid[ident]`.
///
/// * Every entry of `cert.uses_hypotheses` must appear in `declared_nonzero`, and
///   when the multiplier has no explicit positive constant square, `uses_hypotheses`
///   must derive `m ≠ 0` (and justify `m`'s denominator).
/// * Every constraint `g` in `cert.constraints` must appear in `declared_nonneg`.
/// * Every rational denominator in `target`, `multiplier`, `multiplier_sos`,
///   `squares`, and `constraints` must be derivable nonzero from `declared_nonzero`.
pub fn sos_check<F: ExactField + Positive + fmt::Display>(
    target: &RatFn<F>,
    cert: &SosCert<F>,
    declared_nonzero: &[RatFn<F>],
    declared_nonneg: &[RatFn<F>],
) -> KResult<()> {
    let ctx = target.ctx();
    let m = &cert.multiplier;
    let declared_nz_polys: Vec<Poly<F>> = declared_nonzero.iter().map(|h| h.num().clone()).collect();
    let check_den = |rf: &RatFn<F>, hyps: &[Poly<F>], what: &str| -> KResult<()> {
        if rf.den().as_constant().is_some_and(|c| !c.is_zero()) {
            return Ok(());
        }
        if nz_derive(rf.den(), NzDomain::Q, hyps, &[]).is_err() {
            return cert_err(CertDetail::Sos, format!("{what} has undeclared rational denominator {}", rf.den()));
        }
        Ok(())
    };
    for u in &cert.uses_hypotheses {
        if !declared_nonzero.iter().any(|h| h.eq_exact(u)) {
            return cert_err(
                CertDetail::Sos,
                format!("uses_hypotheses entry {u} is not a declared nonzero hypothesis"),
            );
        }
    }
    check_den(target, &declared_nz_polys, "target")?;
    check_den(m, &declared_nz_polys, "multiplier")?;
    match &cert.multiplier_sos {
        Some(ms) => {
            for (_, s) in &ms.terms {
                check_den(s, &declared_nz_polys, "multiplier_sos term")?;
            }
            if !m.eq_exact(&ms.value(&ctx)?) {
                return cert_err(CertDetail::Sos, "multiplier is not the stated SOS");
            }
        }
        None => match m.as_poly().and_then(Poly::as_constant) {
            Some(c) if c.positive() => {}
            _ => return cert_err(CertDetail::Sos, "multiplier positivity not certified"),
        },
    }
    if !has_explicit_positive_constant(cert) {
        if cert.uses_hypotheses.is_empty() {
            return cert_err(
                CertDetail::Sos,
                "multiplier has no explicit positive constant square: uses_hypotheses is required",
            );
        }
        let used_polys: Vec<Poly<F>> = cert.uses_hypotheses.iter().map(|u| u.num().clone()).collect();
        check_den(m, &used_polys, "multiplier")?;
        let m_derived = nz_derive(m.num(), NzDomain::Q, &used_polys, &[]).is_ok();
        let sq_derived = cert.multiplier_sos.as_ref().is_some_and(|ms| {
            ms.terms.iter().any(|(c, s)| {
                c.positive()
                    && check_den(s, &used_polys, "multiplier_sos").is_ok()
                    && nz_derive(s.num(), NzDomain::Q, &used_polys, &[]).is_ok()
            })
        });
        if !m_derived && !sq_derived {
            return cert_err(CertDetail::Sos, "uses_hypotheses does not derive multiplier ≠ 0");
        }
    }
    if m.is_zero() {
        return cert_err(CertDetail::Sos, "multiplier identically zero");
    }
    for (_, s) in &cert.squares.terms {
        check_den(s, &declared_nz_polys, "square term")?;
    }
    let mut rhs = cert.squares.value(&ctx)?;
    for (g, s) in &cert.constraints {
        if !declared_nonneg.iter().any(|h| h.eq_exact(g)) {
            return cert_err(CertDetail::Sos, format!("constraint {g} is not a declared non-negative assumption"));
        }
        check_den(g, &declared_nz_polys, "constraint")?;
        for (_, sq_t) in &s.terms {
            check_den(sq_t, &declared_nz_polys, "constraint square term")?;
        }
        rhs = rhs.add(&g.mul(&s.value(&ctx)?)?)?;
    }
    let r = residue(&m.mul(target)?, &rhs)?;
    if !r.is_zero_poly() {
        return cert_err(CertDetail::Ident, format!("certificate identity fails: residue {r}"));
    }
    Ok(())
}
