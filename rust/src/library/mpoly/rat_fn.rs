use std::fmt;

use crate::kernel::error::{err, ErrorCode, KResult};
use crate::kernel::scalar::{IsZero, NonZero};
use crate::library::field::ExactField;

use super::nonzero::nz;
use super::Poly;

/// A rational function `num/den`, `den ≢ 0`.
#[derive(Clone)]
pub struct RatFn<F: ExactField> {
    num: Poly<F>,
    den: Poly<F>,
}

impl<F: ExactField> RatFn<F> {
    /// A polynomial as a rational function.
    pub fn poly(p: Poly<F>) -> KResult<Self> {
        let one = F::from_int(&p.ctx, 1)?;
        Ok(RatFn { den: Poly::constant(one), num: p })
    }

    /// `num/den`, `den ≢ 0` (else `DivisionByZero`).
    pub fn ratio(num: Poly<F>, den: Poly<F>) -> KResult<Self> {
        if den.is_zero_poly() {
            return err(ErrorCode::DivisionByZero, "rational function with zero denominator");
        }
        RatFn { num, den }.tidy()
    }

    /// Numerator.
    pub fn num(&self) -> &Poly<F> {
        &self.num
    }

    /// Denominator.
    pub fn den(&self) -> &Poly<F> {
        &self.den
    }

    /// Fold a constant denominator into the numerator; cancel when one side
    /// divides the other exactly.
    fn tidy(self) -> KResult<Self> {
        if self.num.is_zero_poly() {
            return RatFn::poly(self.num);
        }
        if let Some(c) = self.den.as_constant() {
            let inv = F::from_int(&self.num.ctx, 1)?.div(&nz(c)?)?;
            return RatFn::poly(self.num.scale(&inv)?);
        }
        if let Some(q) = self.num.exact_div(&self.den)? {
            return RatFn::poly(q);
        }
        Ok(self)
    }

    /// The polynomial, if the denominator is 1.
    pub fn as_poly(&self) -> Option<&Poly<F>> {
        self.den.as_constant().map(|_| &self.num)
    }
}

impl<F: ExactField> IsZero for RatFn<F> {
    fn is_zero(&self) -> bool {
        self.num.is_zero_poly()
    }
}

impl<F: ExactField> ExactField for RatFn<F> {
    type Ctx = F::Ctx;
    fn ctx(&self) -> F::Ctx {
        self.num.ctx.clone()
    }
    fn from_int(ctx: &F::Ctx, n: i128) -> KResult<Self> {
        RatFn::poly(Poly::constant(F::from_int(ctx, n)?))
    }
    fn add(&self, o: &Self) -> KResult<Self> {
        if self.den.eq_poly(&o.den)? {
            return RatFn { num: self.num.add(&o.num)?, den: self.den.clone() }.tidy();
        }
        let num = self.num.mul(&o.den)?.add(&o.num.mul(&self.den)?)?;
        RatFn { num, den: self.den.mul(&o.den)? }.tidy()
    }
    fn sub(&self, o: &Self) -> KResult<Self> {
        self.add(&o.neg()?)
    }
    fn mul(&self, o: &Self) -> KResult<Self> {
        RatFn { num: self.num.mul(&o.num)?, den: self.den.mul(&o.den)? }.tidy()
    }
    fn neg(&self) -> KResult<Self> {
        Ok(RatFn { num: self.num.neg()?, den: self.den.clone() })
    }
    fn div(&self, d: &NonZero<Self>) -> KResult<Self> {
        let d = d.get();
        RatFn { num: self.num.mul(&d.den)?, den: self.den.mul(&d.num)? }.tidy()
    }
    fn eq_exact(&self, o: &Self) -> bool {
        match (self.num.mul(&o.den), o.num.mul(&self.den)) {
            (Ok(a), Ok(b)) => a.eq_poly(&b).unwrap_or(false),
            _ => false,
        }
    }
}

impl<F: ExactField + fmt::Display> fmt::Display for RatFn<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.as_poly() {
            Some(p) => write!(f, "{p}"),
            None => write!(f, "({}) / ({})", self.num, self.den),
        }
    }
}

/// The cross-multiplied residue `num(a − b)` (zero iff `a ≡ b`).
pub fn residue<F: ExactField>(a: &RatFn<F>, b: &RatFn<F>) -> KResult<Poly<F>> {
    a.num.mul(&b.den)?.sub(&b.num.mul(&a.den)?)
}

/// `identity`: `lhs ≡ rhs` as rational functions, else `IdentityFails`.
pub fn identity<F: ExactField + fmt::Display>(lhs: &RatFn<F>, rhs: &RatFn<F>) -> KResult<()> {
    let r = residue(lhs, rhs)?;
    if r.is_zero_poly() {
        Ok(())
    } else {
        err(ErrorCode::IdentityFails, format!("non-zero numerator {r}"))
    }
}
