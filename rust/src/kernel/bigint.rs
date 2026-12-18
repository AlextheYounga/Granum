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

/// Safe limb read returning `0` when out of bounds.
#[inline]
fn limb_at(limbs: &[u64], i: usize) -> u64 {
    limbs.get(i).copied().unwrap_or(0)
}

/// Safe limb write (no-op when out of bounds).
#[inline]
fn set_limb(limbs: &mut [u64; MAX_LIMBS], i: usize, val: u64) {
    if let Some(slot) = limbs.get_mut(i) {
        *slot = val;
    }
}

/// Extract the low 64 bits of a `u128` without narrowing `as` casts.
#[inline]
fn low_u64(x: u128) -> u64 {
    u64::try_from(x & LOW_MASK).unwrap_or(0)
}

/// Extract the high 64 bits of a `u128` without narrowing `as` casts.
#[inline]
fn high_u64(x: u128) -> u64 {
    u64::try_from(x.wrapping_shr(64)).unwrap_or(0)
}

/// Effective limb count (stripping leading zero limbs).
fn effective_len(limbs: &[u64], max_len: usize) -> usize {
    let mut n = max_len.min(limbs.len());
    while n > 0 && limb_at(limbs, n.saturating_sub(1)) == 0 {
        n = n.saturating_sub(1);
    }
    n
}

/// Compare two unsigned limb slices (arbitrary length, ignoring leading zeros).
fn cmp_mag_slice(a: &[u64], b: &[u64]) -> Ordering {
    let al = effective_len(a, a.len());
    let bl = effective_len(b, b.len());
    match al.cmp(&bl) {
        Ordering::Equal => {
            for i in (0..al).rev() {
                match limb_at(a, i).cmp(&limb_at(b, i)) {
                    Ordering::Equal => continue,
                    o => return o,
                }
            }
            Ordering::Equal
        }
        o => o,
    }
}

/// Canonicalize a limb buffer into a [`BigInt`].
fn from_parts(neg: bool, limbs: [u64; MAX_LIMBS]) -> BigInt {
    let len = effective_len(&limbs, MAX_LIMBS);
    BigInt { neg: if len == 0 { false } else { neg }, len: u8::try_from(len).unwrap_or(0), limbs }
}

/// Add magnitudes `a + b`, returning `Overflow` if the sum exceeds `MAX_LIMBS`.
fn add_mag(a: &BigInt, b: &BigInt) -> KResult<[u64; MAX_LIMBS]> {
    let mut out = [0u64; MAX_LIMBS];
    let n = usize::from(a.len).max(usize::from(b.len));
    let mut carry = 0u128;
    for i in 0..n {
        let sum =
            u128::from(limb_at(&a.limbs, i)).saturating_add(u128::from(limb_at(&b.limbs, i))).saturating_add(carry);
        set_limb(&mut out, i, low_u64(sum));
        carry = sum.wrapping_shr(64);
    }
    if carry != 0 {
        if n >= MAX_LIMBS {
            return Err(overflow("bigint add"));
        }
        set_limb(&mut out, n, low_u64(carry));
    }
    Ok(out)
}

/// Subtract magnitudes `a - b`, requiring `|a| >= |b|`.
fn sub_mag(a: &BigInt, b: &BigInt) -> [u64; MAX_LIMBS] {
    let mut out = [0u64; MAX_LIMBS];
    let n = usize::from(a.len);
    let mut borrow = 0u128;
    let base = 1u128.wrapping_shl(64);
    for i in 0..n {
        let ai = u128::from(limb_at(&a.limbs, i));
        let bi = u128::from(limb_at(&b.limbs, i)).saturating_add(borrow);
        if ai >= bi {
            set_limb(&mut out, i, low_u64(ai.saturating_sub(bi)));
            borrow = 0;
        } else {
            let diff = base.saturating_add(ai).saturating_sub(bi);
            set_limb(&mut out, i, low_u64(diff));
            borrow = 1;
        }
    }
    out
}

/// Bit-length of an unsigned limb array.
fn bit_len_limbs(limbs: &[u64], len: usize) -> usize {
    if len == 0 {
        return 0;
    }
    let top = limb_at(limbs, len.saturating_sub(1));
    let lz = usize::try_from(top.leading_zeros()).unwrap_or(64);
    len.saturating_sub(1).saturating_mul(64).saturating_add(64usize.saturating_sub(lz))
}

/// Unsigned long division `num / den` returning `(quotient, remainder)`.
/// Caller guarantees `den` is nonzero.
fn div_rem_mag(num: &BigInt, den: &BigInt) -> ([u64; MAX_LIMBS], [u64; MAX_LIMBS]) {
    let num_len = usize::from(num.len);
    let den_len = usize::from(den.len);
    if num_len == 0 {
        return ([0u64; MAX_LIMBS], [0u64; MAX_LIMBS]);
    }
    let num_slice = num.limbs.get(..num_len).unwrap_or(&[]);
    let den_slice = den.limbs.get(..den_len).unwrap_or(&[]);
    match cmp_mag_slice(num_slice, den_slice) {
        Ordering::Less => return ([0u64; MAX_LIMBS], num.limbs),
        Ordering::Equal => {
            let mut quotient = [0u64; MAX_LIMBS];
            set_limb(&mut quotient, 0, 1);
            return (quotient, [0u64; MAX_LIMBS]);
        }
        Ordering::Greater => {}
    }
    // Fast path: single-limb divisor.
    if den_len == 1 {
        return div_rem_single_limb(num, num_len, limb_at(&den.limbs, 0));
    }
    div_rem_binary_long(num, num_len, den, den_len)
}

/// Fast path of `div_rem_mag`: divide by a single-limb `divisor`.
fn div_rem_single_limb(num: &BigInt, num_len: usize, divisor_limb: u64) -> ([u64; MAX_LIMBS], [u64; MAX_LIMBS]) {
    let divisor = u128::from(divisor_limb);
    let mut quotient = [0u64; MAX_LIMBS];
    let mut remainder = 0u128;
    for index in (0..num_len).rev() {
        let cur = remainder.wrapping_shl(64) | u128::from(limb_at(&num.limbs, index));
        let quotient_limb = cur.checked_div(divisor).unwrap_or(0);
        remainder = cur.checked_rem(divisor).unwrap_or(0);
        set_limb(&mut quotient, index, low_u64(quotient_limb));
    }
    let mut rem = [0u64; MAX_LIMBS];
    set_limb(&mut rem, 0, low_u64(remainder));
    (quotient, rem)
}

/// Multi-limb binary long division: simple, exact, and fast for <= 1024 bits.
fn div_rem_binary_long(
    num: &BigInt,
    num_len: usize,
    den: &BigInt,
    den_len: usize,
) -> ([u64; MAX_LIMBS], [u64; MAX_LIMBS]) {
    let mut quotient = [0u64; MAX_LIMBS];
    let mut remainder = [0u64; MAX_LIMBS];
    let mut remainder_len = 0usize;
    let num_bits = bit_len_limbs(&num.limbs, num_len);
    let den_slice = den.limbs.get(..den_len).unwrap_or(&[]);

    for bit in (0..num_bits).rev() {
        let word = bit.checked_div(64).unwrap_or(0);
        let shift = u32::try_from(bit.checked_rem(64).unwrap_or(0)).unwrap_or(0);
        let incoming = limb_at(&num.limbs, word).wrapping_shr(shift) & 1;
        shift_mag_left(&mut remainder, &mut remainder_len, incoming);

        // If remainder >= den, remainder -= den and set quotient bit.
        let remainder_slice = remainder.get(..remainder_len).unwrap_or(&[]);
        if cmp_mag_slice(remainder_slice, den_slice) != Ordering::Less {
            subtract_mag_in_place(&mut remainder, den, den_len, remainder_len);
            remainder_len = effective_len(&remainder, remainder_len);
            if let Some(slot) = quotient.get_mut(word) {
                *slot |= 1u64.wrapping_shl(shift);
            }
        }
    }

    (quotient, remainder)
}

/// Shift a magnitude one bit left, bringing in `incoming`, and refresh `mag_len`.
fn shift_mag_left(mag: &mut [u64; MAX_LIMBS], mag_len: &mut usize, incoming: u64) {
    let mut carry = incoming;
    let lim = (*mag_len).saturating_add(1).min(MAX_LIMBS);
    for slot in mag.iter_mut().take(lim) {
        let next_carry = slot.wrapping_shr(63);
        *slot = slot.wrapping_shl(1) | carry;
        carry = next_carry;
    }
    if *mag_len < MAX_LIMBS && limb_at(mag, *mag_len) != 0 {
        *mag_len = (*mag_len).saturating_add(1);
    }
    *mag_len = effective_len(mag, *mag_len);
}

/// Subtract `den` from `mag` in place over `sub_len` limbs; caller guarantees `mag >= den`.
fn subtract_mag_in_place(mag: &mut [u64; MAX_LIMBS], den: &BigInt, den_len: usize, sub_len: usize) {
    let mut borrow = 0u128;
    for index in 0..sub_len {
        let mag_limb = u128::from(limb_at(mag, index));
        let den_borrow = if index < den_len { limb_at(&den.limbs, index) } else { 0 };
        let sub = u128::from(den_borrow).saturating_add(borrow);
        if mag_limb >= sub {
            set_limb(mag, index, low_u64(mag_limb.saturating_sub(sub)));
            borrow = 0;
        } else {
            let diff = 1u128.wrapping_shl(64).saturating_add(mag_limb).saturating_sub(sub);
            set_limb(mag, index, low_u64(diff));
            borrow = 1;
        }
    }
}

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
