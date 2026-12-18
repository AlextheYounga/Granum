//! Exact rationals — a **library** type (`Fr[w]` is not a kernel type).
//! A `Rat` is a pair of finite exact integers ([`BigInt`], up to 1024 bits each)
//! with the divisor-nonzero rule: division takes a [`NonZero`]`<Rat>`, and
//! `Rat::ratio(n, 0)` is `DivisionByZero`.
//!
//! A [`Rat`] is always normalized: `den > 0` and `gcd(|num|, den) = 1`, so
//! structural equality is numeric equality. Every operation is exact; a result
//! whose numerator or denominator exceeds the finite `BigInt` ceiling
//! (`1024` bits) is an explicit `Overflow` event. Division by zero is
//! `DivisionByZero`.
//!
//! The std operator traits (`+`, `-`, ...) are deliberately *not* implemented,
//! because they could only signal overflow by panicking.

use core::cmp::Ordering;
use core::fmt;

use crate::kernel::bigint::BigInt;
use crate::kernel::error::{err, ErrorCode, KResult};
use crate::kernel::estimate::EstValue;
use crate::kernel::scalar::{IsZero, NonZero, Z};

/// An exact rational number `num / den` in lowest terms with `den > 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rat {
    num: BigInt,
    den: BigInt,
}

impl Rat {
    /// Zero.
    pub const ZERO: Rat = Rat { num: BigInt::ZERO, den: BigInt::ONE };
    /// One.
    pub const ONE: Rat = Rat { num: BigInt::ONE, den: BigInt::ONE };

    /// `num / den` from [`BigInt`]s, normalized. `den = 0` is `DivisionByZero`.
    pub fn ratio_big(num: BigInt, den: BigInt) -> KResult<Rat> {
        if den.is_zero() {
            return err(ErrorCode::DivisionByZero, format!("{num}/0"));
        }
        if num.is_zero() {
            return Ok(Rat::ZERO);
        }
        let neg = num.is_neg() != den.is_neg();
        let an = num.abs();
        let ad = den.abs();
        let g = BigInt::gcd(an, ad);
        let (n, _) = an.div_rem(g)?;
        let (d, _) = ad.div_rem(g)?;
        Ok(Rat { num: if neg { n.neg() } else { n }, den: d })
    }

    /// `num / den`, normalized. `den = 0` is `DivisionByZero`.
    pub fn ratio(num: i128, den: i128) -> KResult<Rat> {
        Rat::ratio_big(BigInt::from_i128(num), BigInt::from_i128(den))
    }

    /// The integer `n` as a `Rat`.
    pub const fn from_int(n: i128) -> Rat {
        Rat { num: BigInt::from_i128(n), den: BigInt::ONE }
    }

    /// The finite [`BigInt`] `n` as a `Rat`.
    pub const fn from_bigint(n: BigInt) -> Rat {
        Rat { num: n, den: BigInt::ONE }
    }

    /// Exact numerator as a [`BigInt`] (sign carrier).
    pub const fn num_big(self) -> BigInt {
        self.num
    }

    /// Exact denominator as a [`BigInt`] (always `> 0`).
    pub const fn den_big(self) -> BigInt {
        self.den
    }

    /// Numerator as `i128`, if it fits.
    pub const fn num_i128(self) -> Option<i128> {
        self.num.to_i128()
    }

    /// Denominator as `i128`, if it fits.
    pub const fn den_i128(self) -> Option<i128> {
        self.den.to_i128()
    }

    /// True iff `self > 0`.
    pub const fn is_pos(self) -> bool {
        self.num.is_pos()
    }

    /// True iff `self < 0`.
    pub const fn is_neg(self) -> bool {
        self.num.is_neg()
    }

    /// True iff `self >= 0`.
    pub const fn is_nonneg(self) -> bool {
        !self.num.is_neg()
    }

    /// Is this an integer?
    pub const fn is_integer(self) -> bool {
        self.den.is_one()
    }

    /// `-self` (total: sign-magnitude negation never overflows).
    pub fn neg(self) -> KResult<Rat> {
        Ok(Rat { num: self.num.neg(), den: self.den })
    }

    /// `|self|`.
    pub fn abs(self) -> KResult<Rat> {
        Ok(Rat { num: self.num.abs(), den: self.den })
    }

    /// `self + other`, exact.
    pub fn add(self, other: Rat) -> KResult<Rat> {
        // a/b + c/d = (a·(d/g) + c·(b/g)) / (b·(d/g)),  g = gcd(b, d)
        let g = BigInt::gcd(self.den, other.den);
        let (bg, _) = self.den.div_rem(g)?;
        let (dg, _) = other.den.div_rem(g)?;
        let l = self.num.checked_mul(dg)?;
        let r = other.num.checked_mul(bg)?;
        let num = l.checked_add(r)?;
        let den = self.den.checked_mul(dg)?;
        Rat::ratio_big(num, den)
    }

    /// `self - other`, exact.
    pub fn sub(self, other: Rat) -> KResult<Rat> {
        let g = BigInt::gcd(self.den, other.den);
        let (bg, _) = self.den.div_rem(g)?;
        let (dg, _) = other.den.div_rem(g)?;
        let l = self.num.checked_mul(dg)?;
        let r = other.num.checked_mul(bg)?;
        let num = l.checked_sub(r)?;
        let den = self.den.checked_mul(dg)?;
        Rat::ratio_big(num, den)
    }

    /// `self × other`, exact (cross-cancels first to delay overflow).
    pub fn mul(self, other: Rat) -> KResult<Rat> {
        if self.is_zero() || other.is_zero() {
            return Ok(Rat::ZERO);
        }
        let g1 = BigInt::gcd(self.num, other.den);
        let g2 = BigInt::gcd(other.num, self.den);
        let (a, _) = self.num.div_rem(g1)?;
        let (d, _) = other.den.div_rem(g1)?;
        let (c, _) = other.num.div_rem(g2)?;
        let (b, _) = self.den.div_rem(g2)?;
        let num = a.checked_mul(c)?;
        let den = b.checked_mul(d)?;
        Rat::ratio_big(num, den)
    }

    /// `1 / d` for a proven-nonzero `d`.
    pub fn recip(d: &NonZero<Rat>) -> KResult<Rat> {
        let d = *d.get();
        Rat::ratio_big(d.den, d.num)
    }

    /// `nz?(self)`.
    pub fn nz(self) -> Option<NonZero<Rat>> {
        NonZero::new(self)
    }

    /// `frac(a)`: promote a dimensionless, site-free kernel integer
    /// (site must be `None`, kind must be `Kind::None`, grain must be `1`).
    pub fn frac(a: &Z) -> KResult<Rat> {
        if let Some(s) = a.site() {
            return err(
                ErrorCode::UndeclaredSymmetry,
                format!("frac of site-anchored value at {s}: Rat is unanchored"),
            );
        }
        if a.kind() != crate::Kind::None {
            return err(ErrorCode::KindMismatch, format!("frac of kind {:?}: Rat requires Kind::None", a.kind()));
        }
        if !a.grain().is_one() {
            return err(ErrorCode::GrainMismatch, format!("frac of grain {}: Rat is dimensionless", a.grain()));
        }
        Ok(Rat::from_int(a.value()))
    }

    /// `self ÷ d` for a proven-nonzero `d` (the only division).
    pub fn div(self, d: &NonZero<Rat>) -> KResult<Rat> {
        let other = *d.get();
        if self.is_zero() {
            return Ok(Rat::ZERO);
        }
        let g1 = BigInt::gcd(self.num, other.num);
        let g2 = BigInt::gcd(self.den, other.den);
        let (a, _) = self.num.div_rem(g1)?;
        let (c, _) = other.num.div_rem(g1)?;
        let (b, _) = self.den.div_rem(g2)?;
        let (d, _) = other.den.div_rem(g2)?;
        let num = a.checked_mul(d)?;
        let den = b.checked_mul(c)?;
        Rat::ratio_big(num, den)
    }

    /// `self²`.
    pub fn square(self) -> KResult<Rat> {
        self.mul(self)
    }
}

/// Compare `left_num/left_den` with `right_num/right_den` (`left_den, right_den > 0`)
/// exactly, without any multiplication, by comparing continued-fraction
/// expansions. Never overflows.
fn cmp_frac(mut left_num: BigInt, mut left_den: BigInt, mut right_num: BigInt, mut right_den: BigInt) -> Ordering {
    let mut flipped = false;
    loop {
        let (Ok((q1, r1)), Ok((q2, r2))) = (left_num.div_rem_euclid(left_den), right_num.div_rem_euclid(right_den))
        else {
            // Unreachable: left_den, right_den > 0 throughout.
            return Ordering::Equal;
        };
        let ord = match q1.cmp(&q2) {
            Ordering::Equal => match (r1.is_zero(), r2.is_zero()) {
                (true, true) => Ordering::Equal,
                (true, false) => Ordering::Less,
                (false, true) => Ordering::Greater,
                (false, false) => {
                    left_num = left_den;
                    left_den = r1;
                    right_num = right_den;
                    right_den = r2;
                    flipped = !flipped;
                    continue;
                }
            },
            other => other,
        };
        return if flipped { ord.reverse() } else { ord };
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_frac(self.num, self.den, other.num, other.den)
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl IsZero for Rat {
    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }
}

impl EstValue for Rat {
    fn est_le(&self, o: &Rat) -> KResult<bool> {
        Ok(self <= o)
    }
    fn est_nonneg(&self) -> bool {
        self.is_nonneg()
    }
}

/// Library helper for a *declared* Bernoulli estimator (not a kernel default):
/// returns the bound `estimator("bernoulli", r(1−r))` for a frequency `r ∈ [0,1]`
/// (else `NotInGrain`).
pub fn bernoulli(r: Rat) -> KResult<crate::kernel::estimate::Bound<Rat>> {
    if r < Rat::ZERO || r > Rat::ONE {
        return err(ErrorCode::NotInGrain, format!("probability {r} outside [0,1]"));
    }
    Ok(crate::kernel::estimate::Bound::Estimator(crate::kernel::estimate::EstimatorBound::new(
        "bernoulli",
        r.mul(Rat::ONE.sub(r)?)?,
        None,
    )))
}

impl From<i64> for Rat {
    fn from(n: i64) -> Rat {
        Rat::from_int(i128::from(n))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn r(n: i128, d: i128) -> Rat {
        Rat::ratio(n, d).unwrap()
    }

    #[test]
    fn normalization() {
        assert_eq!(r(2, 4), r(1, 2));
        assert_eq!(r(-2, -4), r(1, 2));
        assert_eq!(r(2, -4), r(-1, 2));
        assert_eq!(r(2, -4).den_i128(), Some(2));
        assert_eq!(r(0, -7), Rat::ZERO);
        assert_eq!(Rat::ratio(1, 0).unwrap_err().code, ErrorCode::DivisionByZero);
        assert_eq!(r(i128::MIN, i128::MIN), Rat::ONE);
        assert_eq!(r(i128::MIN, 2).num_i128(), Some(i128::MIN / 2));
        // Values beyond i128 now normalize exactly within 1024-bit BigInt backing.
        assert_eq!(r(-1, i128::MIN).den_big(), BigInt::from_u128(1u128 << 127));
        assert_eq!(r(1, i128::MIN).num_i128(), Some(-1));
    }

    #[test]
    fn field_ops() {
        assert_eq!(r(1, 2).add(r(1, 3)).unwrap(), r(5, 6));
        assert_eq!(r(1, 2).sub(r(1, 3)).unwrap(), r(1, 6));
        assert_eq!(r(2, 3).mul(r(9, 4)).unwrap(), r(3, 2));
        assert_eq!(r(2, 3).div(&r(-4, 9).nz().unwrap()).unwrap(), r(-3, 2));
        assert!(Rat::ZERO.nz().is_none());
        assert_eq!(Rat::recip(&r(-3, 7).nz().unwrap()).unwrap(), r(-7, 3));
        assert_eq!(Rat::frac(&Z::lit(5).unwrap()).unwrap(), Rat::from_int(5));
        let px = crate::kernel::grain::Grain::unit("px").unwrap();
        assert_eq!(Rat::frac(&Z::lit_in(5, px).unwrap()).unwrap_err().code, ErrorCode::GrainMismatch);
        assert_eq!(r(1, 6).add(r(1, 3)).unwrap().add(r(1, 2)).unwrap(), Rat::ONE);
    }

    #[test]
    fn overflow_at_1024_bit_ceiling_and_beyond_i128() {
        let big = Rat::from_int(i128::MAX);
        // Operations beyond i128 now succeed cleanly.
        assert!(big.add(Rat::ONE).is_ok());
        assert!(big.mul(Rat::from_int(2)).is_ok());
        assert!(Rat::from_int(i128::MIN).neg().is_ok());
        assert_eq!(big.mul(r(1, i128::MAX)).unwrap(), Rat::ONE);

        // 50! / 49! == 50, computed via exact 215-bit BigInt rationals.
        let mut f49 = Rat::ONE;
        for k in 2..=49 {
            f49 = f49.mul(Rat::from_int(k)).unwrap();
        }
        let f50 = f49.mul(Rat::from_int(50)).unwrap();
        assert_eq!(f50.div(&f49.nz().unwrap()).unwrap(), Rat::from_int(50));

        // Exceeding the 1024-bit finite ceiling still raises explicit Overflow.
        let mut p2 = Rat::ONE;
        for _ in 0..1023 {
            p2 = p2.mul(Rat::from_int(2)).unwrap();
        }
        assert_eq!(p2.mul(Rat::from_int(2)).unwrap_err().code, ErrorCode::Overflow);
    }

    #[test]
    fn exact_ordering_without_overflow() {
        assert!(r(1, 3) < r(1, 2));
        assert!(r(-1, 2) < r(-1, 3));
        assert!(r(5, 3) > r(3, 2));
        let a = r(i128::MAX - 1, i128::MAX);
        let b = r(i128::MAX - 2, i128::MAX - 1);
        assert!(b < a);
        assert_eq!(a.cmp(&a), Ordering::Equal);
        assert_eq!(r(7, 1).cmp(&Rat::from_int(7)), Ordering::Equal);
        assert_eq!(format!("{} {}", r(-3, 6), Rat::from_int(4)), "-1/2 4");
        let b = bernoulli(r(52, 95)).unwrap();
        assert!(
            matches!(b, crate::kernel::estimate::Bound::Estimator(ref eb) if eb.name() == "bernoulli" && *eb.value() == r(2236, 9025))
        );
        assert_eq!(bernoulli(r(3, 2)).unwrap_err().code, ErrorCode::NotInGrain);
    }
}
