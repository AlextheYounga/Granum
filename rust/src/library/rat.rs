//! Exact rationals — a **library** type (room decision: `Fr[w]` is not a kernel
//! type). A `Rat` is a pair of kernel-checked integers with the divisor-nonzero
//! rule: division takes a [`NonZero`]`<Rat>`, and `Rat::ratio(n, 0)` is
//! `DivisionByZero`.
//!
//! A [`Rat`] is always normalized: `den > 0` and `gcd(|num|, den) = 1`, so
//! structural equality is numeric equality. Every operation is exact; a result
//! whose normalized numerator or denominator does not fit `i128` is a
//! `Overflow` event (i128 backing). Division by zero is `DivisionByZero`.
//!
//! The std operator traits (`+`, `-`, ...) are deliberately *not* implemented,
//! because they could only signal overflow by panicking.

use core::cmp::Ordering;
use core::fmt;

use crate::kernel::error::{err, overflow, ErrorCode, KResult};
use crate::kernel::scalar::{IsZero, NonZero, Z};
use crate::kernel::estimate::EstValue;

/// An exact rational number `num / den` in lowest terms with `den > 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rat {
    num: i128,
    den: i128,
}

fn gcd_u(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a.checked_rem(b).unwrap_or(0); // b ≠ 0
        a = b;
        b = r;
    }
    a
}

/// gcd of the magnitudes, as a positive `i128`. Callers guarantee at least one
/// argument lies in `1..=i128::MAX`, so the gcd fits.
fn gcd_i(a: i128, b: i128) -> KResult<i128> {
    i128::try_from(gcd_u(a.unsigned_abs(), b.unsigned_abs())).map_err(|_| overflow("gcd"))
}

fn widen(op: &'static str) -> crate::kernel::error::KernelError {
    overflow(op)
}

impl Rat {
    /// Zero.
    pub const ZERO: Rat = Rat { num: 0, den: 1 };
    /// One.
    pub const ONE: Rat = Rat { num: 1, den: 1 };

    /// `num / den`, normalized. `den = 0` is `DivisionByZero`.
    pub fn ratio(num: i128, den: i128) -> KResult<Rat> {
        if den == 0 {
            return err(ErrorCode::DivisionByZero, format!("{num}/0"));
        }
        if num == 0 {
            return Ok(Rat::ZERO);
        }
        let den_in = den;
        let (n, d) = (num.unsigned_abs(), den.unsigned_abs());
        let g = gcd_u(n, d); // ≥ 1
        let n = n.checked_div(g).ok_or(widen("normalize"))?;
        let d = d.checked_div(g).ok_or(widen("normalize"))?;
        let den = i128::try_from(d).map_err(|_| widen("normalize"))?;
        let num = if (num < 0) != (den_in < 0) {
            0i128.checked_sub_unsigned(n).ok_or(widen("normalize"))?
        } else {
            i128::try_from(n).map_err(|_| widen("normalize"))?
        };
        Ok(Rat { num, den })
    }

    /// The integer `n`.
    pub fn from_int(n: i128) -> Rat {
        Rat { num: n, den: 1 }
    }

    /// Numerator (sign carrier).
    pub fn num(self) -> i128 {
        self.num
    }

    /// Denominator (always `> 0`).
    pub fn den(self) -> i128 {
        self.den
    }

    /// Is this an integer?
    pub fn is_integer(self) -> bool {
        self.den == 1
    }

    /// `-self`.
    pub fn neg(self) -> KResult<Rat> {
        Ok(Rat { num: self.num.checked_neg().ok_or(widen("neg"))?, den: self.den })
    }

    /// `|self|`.
    pub fn abs(self) -> KResult<Rat> {
        if self.num < 0 {
            self.neg()
        } else {
            Ok(self)
        }
    }

    /// `self + other`, exact.
    pub fn add(self, other: Rat) -> KResult<Rat> {
        // a/b + c/d = (a·(d/g) + c·(b/g)) / (b·(d/g)),  g = gcd(b, d)
        let g = gcd_i(self.den, other.den)?;
        let bg = self.den.checked_div(g).ok_or(widen("add"))?;
        let dg = other.den.checked_div(g).ok_or(widen("add"))?;
        let l = self.num.checked_mul(dg).ok_or(widen("add"))?;
        let r = other.num.checked_mul(bg).ok_or(widen("add"))?;
        let num = l.checked_add(r).ok_or(widen("add"))?;
        let den = self.den.checked_mul(dg).ok_or(widen("add"))?;
        Rat::ratio(num, den)
    }

    /// `self - other`, exact.
    pub fn sub(self, other: Rat) -> KResult<Rat> {
        // Avoid negating other.num (which fails for i128::MIN) when possible.
        let g = gcd_i(self.den, other.den)?;
        let bg = self.den.checked_div(g).ok_or(widen("sub"))?;
        let dg = other.den.checked_div(g).ok_or(widen("sub"))?;
        let l = self.num.checked_mul(dg).ok_or(widen("sub"))?;
        let r = other.num.checked_mul(bg).ok_or(widen("sub"))?;
        let num = l.checked_sub(r).ok_or(widen("sub"))?;
        let den = self.den.checked_mul(dg).ok_or(widen("sub"))?;
        Rat::ratio(num, den)
    }

    /// `self × other`, exact (cross-cancels first to delay overflow).
    pub fn mul(self, other: Rat) -> KResult<Rat> {
        if self.is_zero() || other.is_zero() {
            return Ok(Rat::ZERO);
        }
        let g1 = gcd_i(self.num, other.den)?;
        let g2 = gcd_i(other.num, self.den)?;
        let a = self.num.checked_div(g1).ok_or(widen("mul"))?;
        let d = other.den.checked_div(g1).ok_or(widen("mul"))?;
        let c = other.num.checked_div(g2).ok_or(widen("mul"))?;
        let b = self.den.checked_div(g2).ok_or(widen("mul"))?;
        let num = a.checked_mul(c).ok_or(widen("mul"))?;
        let den = b.checked_mul(d).ok_or(widen("mul"))?;
        Rat::ratio(num, den)
    }

    /// `1 / d` for a proven-nonzero `d`.
    pub fn recip(d: &NonZero<Rat>) -> KResult<Rat> {
        let d = *d.get();
        Rat::ratio(d.den, d.num)
    }

    /// `nz?(self)`.
    pub fn nz(self) -> Option<NonZero<Rat>> {
        NonZero::new(self)
    }

    /// `frac(a)`: promote a dimensionless kernel integer (grain must be `1`).
    pub fn frac(a: &Z) -> KResult<Rat> {
        if !a.grain().is_one() {
            return err(ErrorCode::GrainMismatch, format!("frac of grain {}: Rat is dimensionless", a.grain()));
        }
        if a.kind() != crate::Kind::None {
            return err(ErrorCode::KindMismatch, format!("frac of kind {:?}: Rat requires Kind::None", a.kind()));
        }
        Ok(Rat::from_int(a.value()))
    }

    /// `self ÷ d` for a proven-nonzero `d` (the only division).
    pub fn div(self, d: &NonZero<Rat>) -> KResult<Rat> {
        let other = *d.get();
        if self.is_zero() {
            return Ok(Rat::ZERO);
        }
        // (a/b) / (c/d) = (a/b) · (d/c), done with cancellation and sign care.
        let g1 = gcd_i(self.num, other.num)?;
        let g2 = gcd_i(self.den, other.den)?;
        let a = self.num.checked_div(g1).ok_or(widen("div"))?;
        let c = other.num.checked_div(g1).ok_or(widen("div"))?;
        let b = self.den.checked_div(g2).ok_or(widen("div"))?;
        let d = other.den.checked_div(g2).ok_or(widen("div"))?;
        let num = a.checked_mul(d).ok_or(widen("div"))?;
        let den = b.checked_mul(c).ok_or(widen("div"))?;
        Rat::ratio(num, den)
    }

    /// `self²`.
    pub fn square(self) -> KResult<Rat> {
        self.mul(self)
    }
}

/// Compare `a/b` with `c/d` (`b, d > 0`) exactly, without any multiplication,
/// by comparing continued-fraction expansions. Never overflows.
fn cmp_frac(mut a: i128, mut b: i128, mut c: i128, mut d: i128) -> Ordering {
    let mut flipped = false;
    loop {
        let (Some(q1), Some(r1), Some(q2), Some(r2)) =
            (a.checked_div_euclid(b), a.checked_rem_euclid(b), c.checked_div_euclid(d), c.checked_rem_euclid(d))
        else {
            // Unreachable: b, d > 0 throughout.
            return Ordering::Equal;
        };
        let ord = match q1.cmp(&q2) {
            Ordering::Equal => match (r1 == 0, r2 == 0) {
                (true, true) => Ordering::Equal,
                (true, false) => Ordering::Less,
                (false, true) => Ordering::Greater,
                (false, false) => {
                    // r1/b ? r2/d  ⇔  d/r2 ? b/r1 ; recurse on (b/r1) vs (d/r2), flipped.
                    a = b;
                    b = r1;
                    c = d;
                    d = r2;
                    flipped = !flipped;
                    continue;
                }
            },
            o => o,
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
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl IsZero for Rat {
    fn is_zero(&self) -> bool {
        self.num == 0
    }
}

impl EstValue for Rat {
    fn est_le(&self, o: &Rat) -> KResult<bool> {
        Ok(self <= o)
    }
    fn est_nonneg(&self) -> bool {
        self.num >= 0
    }
}

/// Library helper for a *declared* Bernoulli estimator (not a kernel default):
/// returns the bound `estimator("bernoulli", r(1−r))` for a frequency `r ∈ [0,1]`
/// (else `NotInGrain`).
pub fn bernoulli(r: Rat) -> KResult<crate::kernel::estimate::Bound<Rat>> {
    if r < Rat::ZERO || r > Rat::ONE {
        return err(ErrorCode::NotInGrain, format!("probability {r} outside [0,1]"));
    }
    Ok(crate::kernel::estimate::Bound::Estimator { name: "bernoulli", value: r.mul(Rat::ONE.sub(r)?)?, cert: None })
}

impl From<i64> for Rat {
    fn from(n: i64) -> Rat {
        Rat::from_int(i128::from(n))
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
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
        assert_eq!(r(2, -4).den(), 2);
        assert_eq!(r(0, -7), Rat::ZERO);
        assert_eq!(Rat::ratio(1, 0).unwrap_err().code, ErrorCode::DivisionByZero);
        assert_eq!(r(i128::MIN, i128::MIN), Rat::ONE);
        assert_eq!(r(i128::MIN, 2).num(), i128::MIN / 2);
        // -1 / MIN = 1/2^127: denominator does not fit.
        assert_eq!(Rat::ratio(-1, i128::MIN).unwrap_err().code, ErrorCode::Overflow);
        assert_eq!(Rat::ratio(1, i128::MIN).unwrap_err().code, ErrorCode::Overflow);
    }

    #[test]
    fn field_ops() {
        assert_eq!(r(1, 2).add(r(1, 3)).unwrap(), r(5, 6));
        assert_eq!(r(1, 2).sub(r(1, 3)).unwrap(), r(1, 6));
        assert_eq!(r(2, 3).mul(r(9, 4)).unwrap(), r(3, 2));
        assert_eq!(r(2, 3).div(&r(-4, 9).nz().unwrap()).unwrap(), r(-3, 2));
        assert!(Rat::ZERO.nz().is_none()); // division by zero cannot even be written
        assert_eq!(Rat::recip(&r(-3, 7).nz().unwrap()).unwrap(), r(-7, 3));
        assert_eq!(Rat::frac(&Z::lit(5).unwrap()).unwrap(), Rat::from_int(5));
        let px = crate::kernel::grain::Grain::unit("px");
        assert_eq!(Rat::frac(&Z::lit_in(5, px).unwrap()).unwrap_err().code, ErrorCode::GrainMismatch);
        assert_eq!(r(1, 6).add(r(1, 3)).unwrap().add(r(1, 2)).unwrap(), Rat::ONE);
    }

    #[test]
    fn overflow_is_widen() {
        let big = Rat::from_int(i128::MAX);
        assert_eq!(big.add(Rat::ONE).unwrap_err().code, ErrorCode::Overflow);
        assert_eq!(big.mul(Rat::from_int(2)).unwrap_err().code, ErrorCode::Overflow);
        assert_eq!(Rat::from_int(i128::MIN).neg().unwrap_err().code, ErrorCode::Overflow);
        // Cross-cancellation avoids spurious overflow.
        assert_eq!(big.mul(r(1, i128::MAX)).unwrap(), Rat::ONE);
    }

    #[test]
    fn exact_ordering_without_overflow() {
        assert!(r(1, 3) < r(1, 2));
        assert!(r(-1, 2) < r(-1, 3));
        assert!(r(5, 3) > r(3, 2));
        let a = r(i128::MAX - 1, i128::MAX);
        let b = r(i128::MAX - 2, i128::MAX - 1);
        // Cross-multiplication would overflow i128; the continued-fraction compare does not.
        assert!(b < a);
        assert_eq!(a.cmp(&a), Ordering::Equal);
        assert_eq!(r(7, 1).cmp(&Rat::from_int(7)), Ordering::Equal);
        assert_eq!(format!("{} {}", r(-3, 6), Rat::from_int(4)), "-1/2 4");
        let b = bernoulli(r(52, 95)).unwrap();
        assert!(matches!(b, crate::kernel::estimate::Bound::Estimator { name: "bernoulli", value, .. } if value == r(2236, 9025)));
        assert_eq!(bernoulli(r(3, 2)).unwrap_err().code, ErrorCode::NotInGrain);
    }
}
