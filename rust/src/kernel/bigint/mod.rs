//! Finite, fixed-capacity exact signed integers (up to 1024 bits, zero heap
//! allocation, zero external crates).
//!
//! Every [`BigInt`] has a canonical sign-magnitude representation backed by up
//! to [`MAX_LIMBS`] little-endian `u64` limbs (`1024` bits, covering values up
//! to `2^1024 - 1`). Unused upper limbs are always zero, and zero always has
//! `neg = false` and `len = 0`, so structural equality and hashing match
//! numeric equality.
//!
//! Arithmetic is exact and total: any result exceeding [`MAX_BITS`] returns
//! `Err(ErrorCode::Overflow)` rather than wrapping or allocating unboundedly.

use core::cmp::Ordering;
use core::fmt;

use crate::kernel::error::{err, overflow, ErrorCode, KResult};

use self::division::div_rem_mag;
use self::limbs::{bit_len_limbs, cmp_mag_slice, from_parts, limb_at, set_limb};

/// Number of 64-bit limbs in a [`BigInt`].
pub const MAX_LIMBS: usize = 16;

/// Maximum magnitude bit-width representable by a [`BigInt`] (`1024` bits).
pub const MAX_BITS: usize = MAX_LIMBS.saturating_mul(64);

const LOW_MASK: u128 = 0xFFFF_FFFF_FFFF_FFFF;

/// A finite signed integer up to [`MAX_BITS`] bits in magnitude.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BigInt {
    neg: bool,
    len: u8,
    limbs: [u64; MAX_LIMBS],
}

mod arithmetic;
mod division;
mod limbs;

impl BigInt {
    /// Zero.
    pub const ZERO: BigInt = BigInt { neg: false, len: 0, limbs: [0u64; MAX_LIMBS] };

    /// One.
    pub const ONE: BigInt = BigInt { neg: false, len: 1, limbs: [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };

    /// Construct from an unsigned `u128`.
    pub const fn from_u128(n: u128) -> BigInt {
        if n == 0 {
            return BigInt::ZERO;
        }
        let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] = n.to_le_bytes();
        let lo = u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]);
        let hi = u64::from_le_bytes([b8, b9, b10, b11, b12, b13, b14, b15]);
        BigInt {
            neg: false,
            len: if hi != 0 { 2 } else { 1 },
            limbs: [lo, hi, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        }
    }

    /// Construct from a signed `i128`.
    pub const fn from_i128(n: i128) -> BigInt {
        if n == 0 {
            return BigInt::ZERO;
        }
        let mut b = BigInt::from_u128(n.unsigned_abs());
        b.neg = n < 0;
        b
    }

    /// Largest unsigned value of width `w`: `2^w - 1`, for `1 <= w <= MAX_BITS`.
    pub fn unsigned_limit(w: u32) -> KResult<BigInt> {
        if w == 0 {
            return Err(crate::kernel::error::KernelError::new(ErrorCode::WidthMismatch, "width must be >= 1"));
        }
        if usize::try_from(w).map_or(true, |wu| wu > MAX_BITS) {
            return Err(crate::kernel::error::KernelError::new(
                ErrorCode::Overflow,
                format!("width {w} exceeds {MAX_BITS}-bit kernel limit"),
            ));
        }
        let mut limbs = [0u64; MAX_LIMBS];
        let full = usize::try_from(w / 64).unwrap_or(MAX_LIMBS);
        let rem = w % 64;
        for limb in limbs.iter_mut().take(full) {
            *limb = u64::MAX;
        }
        if rem > 0 {
            set_limb(&mut limbs, full, 1u64.wrapping_shl(rem).wrapping_sub(1));
        }
        Ok(from_parts(false, limbs))
    }

    /// Largest signed value of width `w`: `2^(w - 1) - 1`, for `1 <= w <= MAX_BITS`.
    pub fn signed_limit(w: u32) -> KResult<BigInt> {
        if w == 0 {
            return err(ErrorCode::WidthMismatch, "width must be >= 1");
        }
        let max_w = u32::try_from(MAX_BITS).unwrap_or(1024);
        if w > max_w {
            return Err(overflow("bigint signed_limit"));
        }
        let bits = usize::try_from(w.saturating_sub(1)).unwrap_or(0);
        let full = bits.checked_div(64).unwrap_or(0);
        let rem = u32::try_from(bits.checked_rem(64).unwrap_or(0)).unwrap_or(0);
        let mut limbs = [0u64; MAX_LIMBS];
        for i in 0..full {
            set_limb(&mut limbs, i, u64::MAX);
        }
        if rem > 0 {
            let mask = u64::MAX.wrapping_shr(64u32.saturating_sub(rem));
            set_limb(&mut limbs, full, mask);
        }
        Ok(from_parts(false, limbs))
    }

    /// Parse a signed base-10 integer string (no whitespace or decimals).
    pub fn from_decimal(s: &str) -> KResult<BigInt> {
        let (neg, digits) = if let Some(rest) = s.strip_prefix('-') {
            (true, rest)
        } else if let Some(rest) = s.strip_prefix('+') {
            (false, rest)
        } else {
            (false, s)
        };
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return err(ErrorCode::NotInGrain, format!("invalid decimal integer: {s:?}"));
        }
        let mut acc = BigInt::ZERO;
        let ten = BigInt::from_u128(10);
        for b in digits.bytes() {
            acc = acc.checked_mul(ten)?;
            let d = BigInt::from_u128(u128::from(b.saturating_sub(b'0')));
            acc = acc.checked_add(d)?;
        }
        Ok(if neg { acc.neg() } else { acc })
    }

    /// Exact conversion to `u128` if non-negative and within `0..=u128::MAX`.
    pub const fn to_u128(self) -> Option<u128> {
        if self.neg || self.len > 2 {
            return None;
        }
        let [lo, hi, ..] = self.limbs;
        let v = (lo as u128) | ((hi as u128).wrapping_shl(64));
        Some(v)
    }

    /// Exact conversion to `i128` if within `i128::MIN..=i128::MAX`.
    pub const fn to_i128(self) -> Option<i128> {
        if self.len > 2 {
            return None;
        }
        let [lo, hi, ..] = self.limbs;
        let mag = (lo as u128) | ((hi as u128).wrapping_shl(64));
        let max_pos = i128::MAX.unsigned_abs();
        if !self.neg {
            if mag <= max_pos {
                Some(i128::from_le_bytes(mag.to_le_bytes()))
            } else {
                None
            }
        } else {
            let min_mag = i128::MIN.unsigned_abs();
            if mag < min_mag {
                Some(i128::from_le_bytes(mag.to_le_bytes()).wrapping_neg())
            } else if mag == min_mag {
                Some(i128::MIN)
            } else {
                None
            }
        }
    }

    /// True iff `self == 0`.
    pub const fn is_zero(self) -> bool {
        self.len == 0
    }

    /// True iff `self == 1`.
    pub const fn is_one(self) -> bool {
        let [lo, ..] = self.limbs;
        !self.neg && self.len == 1 && lo == 1
    }

    /// True iff `self < 0`.
    pub const fn is_neg(self) -> bool {
        self.neg && self.len > 0
    }

    /// True iff `self > 0`.
    pub const fn is_pos(self) -> bool {
        !self.neg && self.len > 0
    }

    /// Magnitude bit-width (`0` for `0`).
    pub fn bit_width(self) -> usize {
        bit_len_limbs(&self.limbs, usize::from(self.len))
    }

    /// `-self` (total — sign-magnitude cannot overflow).
    pub const fn neg(self) -> BigInt {
        if self.len == 0 {
            self
        } else {
            BigInt { neg: !self.neg, len: self.len, limbs: self.limbs }
        }
    }

    /// `|self|` (total).
    pub const fn abs(self) -> BigInt {
        BigInt { neg: false, len: self.len, limbs: self.limbs }
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        let a_slice = self.limbs.get(..usize::from(self.len)).unwrap_or(&[]);
        let b_slice = other.limbs.get(..usize::from(other.len)).unwrap_or(&[]);
        match (self.is_neg(), other.is_neg()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => cmp_mag_slice(a_slice, b_slice),
            (true, true) => cmp_mag_slice(b_slice, a_slice),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl From<i128> for BigInt {
    fn from(n: i128) -> Self {
        BigInt::from_i128(n)
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        if self.neg {
            write!(f, "-")?;
        }
        // Fast path for values fitting in u128.
        if let Some(u) = self.abs().to_u128() {
            return write!(f, "{u}");
        }
        // Chunk by 10^18 using single-limb division.
        const CHUNK: u64 = 1_000_000_000_000_000_000;
        let mut cur = self.abs();
        let divisor = BigInt::from_u128(u128::from(CHUNK));
        // 2^1024 - 1 < 10^309, so at most 18 base-10^18 chunks (zero heap allocation).
        let mut parts = [0u64; 18];
        let mut len: usize = 0;
        while !cur.is_zero() {
            let (ql, rl) = div_rem_mag(&cur, &divisor);
            if let Some(slot) = parts.get_mut(len) {
                *slot = limb_at(&rl, 0);
                len = len.saturating_add(1);
            }
            cur = from_parts(false, ql);
        }
        if let Some((&top, rest)) = parts.get(..len).and_then(<[u64]>::split_last) {
            write!(f, "{top}")?;
            for &p in rest.iter().rev() {
                write!(f, "{p:018}")?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn basic_arithmetic_and_i128_roundtrip() {
        for &v in &[0i128, 1, -1, 42, -42, i128::MAX, i128::MIN] {
            let b = BigInt::from_i128(v);
            assert_eq!(b.to_i128(), Some(v));
            assert_eq!(b.to_string(), v.to_string());
        }
        let a = BigInt::from_i128(i128::MAX);
        let sum = a.checked_add(a).unwrap();
        assert_eq!(sum.to_i128(), None);
        assert_eq!(sum.checked_sub(a).unwrap(), a);
        let prod = a.checked_mul(a).unwrap();
        let (q, r) = prod.div_rem(a).unwrap();
        assert_eq!(q, a);
        assert!(r.is_zero());
    }

    #[test]
    fn factorial_50_and_gcd_exceed_i128_cleanly() {
        // 50! ≈ 3.04 × 10^64 (215 bits, well above i128's 127 bits).
        let mut f = BigInt::ONE;
        for k in 2..=50u128 {
            f = f.checked_mul(BigInt::from_u128(k)).unwrap();
        }
        assert_eq!(f.to_string(), "30414093201713378043612608166064768844377641568960512000000000000");
        let g = BigInt::gcd(f, BigInt::from_u128(1_000_000_000_000));
        assert_eq!(g, BigInt::from_u128(1_000_000_000_000));
    }

    #[test]
    fn overflow_at_1024_bits_is_explicit_error() {
        let mut x = BigInt::ONE;
        let two = BigInt::from_u128(2);
        for _ in 0..1023 {
            x = x.checked_mul(two).unwrap();
        }
        assert_eq!(x.bit_width(), 1024);
        assert_eq!(x.checked_mul(two).unwrap_err().code, ErrorCode::Overflow);
    }

    #[test]
    fn signed_limit_matches_128_and_512_bits() {
        assert_eq!(BigInt::signed_limit(128).unwrap(), BigInt::from_i128(i128::MAX));
        assert_eq!(BigInt::signed_limit(1).unwrap(), BigInt::ZERO);
        let lim512 = BigInt::signed_limit(512).unwrap();
        assert_eq!(lim512.bit_width(), 511);
        assert_eq!(BigInt::signed_limit(1025).unwrap_err().code, ErrorCode::Overflow);
    }
}
