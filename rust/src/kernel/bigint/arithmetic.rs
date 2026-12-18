//! Checked arithmetic, division and gcd methods for [`BigInt`].

use core::cmp::Ordering;

use crate::kernel::error::{err, overflow, ErrorCode, KResult};

use super::division::div_rem_mag;
use super::limbs::{add_mag, cmp_mag_slice, from_parts, high_u64, limb_at, low_u64, set_limb, sub_mag};
use super::{BigInt, LOW_MASK, MAX_LIMBS};

impl BigInt {
    /// Exact `self + rhs`.
    pub fn checked_add(self, rhs: BigInt) -> KResult<BigInt> {
        if self.is_zero() {
            return Ok(rhs);
        }
        if rhs.is_zero() {
            return Ok(self);
        }
        if self.neg == rhs.neg {
            let limbs = add_mag(&self, &rhs)?;
            Ok(from_parts(self.neg, limbs))
        } else {
            let a_slice = self.limbs.get(..usize::from(self.len)).unwrap_or(&[]);
            let b_slice = rhs.limbs.get(..usize::from(rhs.len)).unwrap_or(&[]);
            match cmp_mag_slice(a_slice, b_slice) {
                Ordering::Equal => Ok(BigInt::ZERO),
                Ordering::Greater => Ok(from_parts(self.neg, sub_mag(&self, &rhs))),
                Ordering::Less => Ok(from_parts(rhs.neg, sub_mag(&rhs, &self))),
            }
        }
    }

    /// Exact `self - rhs`.
    pub fn checked_sub(self, rhs: BigInt) -> KResult<BigInt> {
        self.checked_add(rhs.neg())
    }

    /// Exact `self * rhs`.
    pub fn checked_mul(self, rhs: BigInt) -> KResult<BigInt> {
        if self.is_zero() || rhs.is_zero() {
            return Ok(BigInt::ZERO);
        }
        let al = usize::from(self.len);
        let bl = usize::from(rhs.len);
        let mut out = [0u64; MAX_LIMBS];
        for i in 0..al {
            let ai = u128::from(limb_at(&self.limbs, i));
            let mut carry = 0u128;
            for j in 0..bl {
                let bj = u128::from(limb_at(&rhs.limbs, j));
                let prod = ai.saturating_mul(bj).saturating_add(carry);
                let k = i.saturating_add(j);
                if k >= MAX_LIMBS {
                    if prod != 0 {
                        return Err(overflow("bigint mul"));
                    }
                    carry = 0;
                    continue;
                }
                let sum = u128::from(limb_at(&out, k)).saturating_add(prod & LOW_MASK);
                set_limb(&mut out, k, low_u64(sum));
                carry = u128::from(high_u64(prod)).saturating_add(u128::from(high_u64(sum)));
            }
            let mut k = i.saturating_add(bl);
            while carry != 0 {
                if k >= MAX_LIMBS {
                    return Err(overflow("bigint mul"));
                }
                let sum = u128::from(limb_at(&out, k)).saturating_add(carry);
                set_limb(&mut out, k, low_u64(sum));
                carry = sum.wrapping_shr(64);
                k = k.saturating_add(1);
            }
        }
        Ok(from_parts(self.neg != rhs.neg, out))
    }

    /// Truncating division `(q, r)` with `self = q * rhs + r` and `|r| < |rhs|`.
    pub fn div_rem(self, rhs: BigInt) -> KResult<(BigInt, BigInt)> {
        if rhs.is_zero() {
            return err(ErrorCode::DivisionByZero, "bigint division by zero");
        }
        if self.is_zero() {
            return Ok((BigInt::ZERO, BigInt::ZERO));
        }
        let (ql, rl) = div_rem_mag(&self, &rhs);
        let q = from_parts(self.neg != rhs.neg, ql);
        let r = from_parts(self.neg, rl);
        Ok((q, r))
    }

    /// Euclidean division `(q, r)` with `0 <= r < |rhs|` (used by continued-fraction `Rat::cmp`).
    pub fn div_rem_euclid(self, rhs: BigInt) -> KResult<(BigInt, BigInt)> {
        let (q, r) = self.div_rem(rhs)?;
        if r.is_neg() {
            if rhs.is_pos() {
                let q2 = q.checked_sub(BigInt::ONE)?;
                let r2 = r.checked_add(rhs)?;
                Ok((q2, r2))
            } else {
                let q2 = q.checked_add(BigInt::ONE)?;
                let r2 = r.checked_sub(rhs)?;
                Ok((q2, r2))
            }
        } else {
            Ok((q, r))
        }
    }

    /// Non-negative greatest common divisor `gcd(|a|, |b|)`.
    pub fn gcd(lhs: BigInt, rhs: BigInt) -> BigInt {
        let mut left = lhs.abs();
        let mut right = rhs.abs();
        while !right.is_zero() {
            let (_, remainder) = div_rem_mag(&left, &right);
            left = right;
            right = from_parts(false, remainder);
        }
        left
    }
}
