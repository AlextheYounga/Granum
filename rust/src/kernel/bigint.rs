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
pub const MAX_BITS: usize = MAX_LIMBS * 64;

/// A finite signed integer up to [`MAX_BITS`] bits in magnitude.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BigInt {
    neg: bool,
    len: u8,
    limbs: [u64; MAX_LIMBS],
}

/// Compare two unsigned limb slices (arbitrary length, ignoring leading zeros).
fn cmp_mag_slice(a: &[u64], b: &[u64]) -> Ordering {
    let mut al = a.len();
    while al > 0 && a[al - 1] == 0 {
        al -= 1;
    }
    let mut bl = b.len();
    while bl > 0 && b[bl - 1] == 0 {
        bl -= 1;
    }
    match al.cmp(&bl) {
        Ordering::Equal => {
            for i in (0..al).rev() {
                match a[i].cmp(&b[i]) {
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
    let mut len = MAX_LIMBS;
    while len > 0 && limbs[len - 1] == 0 {
        len -= 1;
    }
    BigInt {
        neg: if len == 0 { false } else { neg },
        len: len as u8,
        limbs,
    }
}

/// Add magnitudes `a + b`, returning `Overflow` if the sum exceeds `MAX_LIMBS`.
fn add_mag(a: &BigInt, b: &BigInt) -> KResult<[u64; MAX_LIMBS]> {
    let mut out = [0u64; MAX_LIMBS];
    let n = (a.len as usize).max(b.len as usize);
    let mut carry = 0u128;
    for i in 0..n {
        let sum = (a.limbs[i] as u128) + (b.limbs[i] as u128) + carry;
        out[i] = sum as u64;
        carry = sum >> 64;
    }
    if carry != 0 {
        if n >= MAX_LIMBS {
            return Err(overflow("bigint add"));
        }
        out[n] = carry as u64;
    }
    Ok(out)
}

/// Subtract magnitudes `a - b`, requiring `|a| >= |b|`.
fn sub_mag(a: &BigInt, b: &BigInt) -> [u64; MAX_LIMBS] {
    let mut out = [0u64; MAX_LIMBS];
    let n = a.len as usize;
    let mut borrow = 0u128;
    for i in 0..n {
        let ai = a.limbs[i] as u128;
        let bi = (b.limbs[i] as u128) + borrow;
        if ai >= bi {
            out[i] = (ai - bi) as u64;
            borrow = 0;
        } else {
            out[i] = ((1u128 << 64) + ai - bi) as u64;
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
    let top = limbs[len - 1];
    (len - 1) * 64 + (64 - top.leading_zeros() as usize)
}

/// Unsigned long division `num / den` returning `(quotient, remainder)`.
/// Caller guarantees `den` is nonzero.
fn div_rem_mag(num: &BigInt, den: &BigInt) -> ([u64; MAX_LIMBS], [u64; MAX_LIMBS]) {
    let nlen = num.len as usize;
    let dlen = den.len as usize;
    if nlen == 0 {
        return ([0u64; MAX_LIMBS], [0u64; MAX_LIMBS]);
    }
    match cmp_mag_slice(&num.limbs[..nlen], &den.limbs[..dlen]) {
        Ordering::Less => return ([0u64; MAX_LIMBS], num.limbs),
        Ordering::Equal => {
            let mut q = [0u64; MAX_LIMBS];
            q[0] = 1;
            return (q, [0u64; MAX_LIMBS]);
        }
        Ordering::Greater => {}
    }

    // Fast path: single-limb divisor.
    if dlen == 1 {
        let d = den.limbs[0] as u128;
        let mut q = [0u64; MAX_LIMBS];
        let mut rem = 0u128;
        for i in (0..nlen).rev() {
            let cur = (rem << 64) | (num.limbs[i] as u128);
            q[i] = (cur / d) as u64;
            rem = cur % d;
        }
        let mut r = [0u64; MAX_LIMBS];
        r[0] = rem as u64;
        return (q, r);
    }

    // Multi-limb binary long division: simple, exact, and fast for <= 1024 bits.
    let mut q = [0u64; MAX_LIMBS];
    let mut r = [0u64; MAX_LIMBS];
    let mut r_len = 0usize;
    let nbits = bit_len_limbs(&num.limbs, nlen);

    for bit in (0..nbits).rev() {
        // r <<= 1
        let mut carry = (num.limbs[bit / 64] >> (bit % 64)) & 1;
        let lim = (r_len + 1).min(MAX_LIMBS);
        for slot in r.iter_mut().take(lim) {
            let next_carry = *slot >> 63;
            *slot = (*slot << 1) | carry;
            carry = next_carry;
        }
        if r_len < MAX_LIMBS && r[r_len] != 0 {
            r_len += 1;
        }
        while r_len > 0 && r[r_len - 1] == 0 {
            r_len -= 1;
        }

        // If r >= den, r -= den and set q[bit] = 1.
        if cmp_mag_slice(&r[..r_len], &den.limbs[..dlen]) != Ordering::Less {
            let mut borrow = 0u128;
            for i in 0..r_len {
                let ri = r[i] as u128;
                let di = (if i < dlen { den.limbs[i] as u128 } else { 0 }) + borrow;
                if ri >= di {
                    r[i] = (ri - di) as u64;
                    borrow = 0;
                } else {
                    r[i] = ((1u128 << 64) + ri - di) as u64;
                    borrow = 1;
                }
            }
            while r_len > 0 && r[r_len - 1] == 0 {
                r_len -= 1;
            }
            q[bit / 64] |= 1u64 << (bit % 64);
        }
    }

    (q, r)
}

impl BigInt {
    /// Zero.
    pub const ZERO: BigInt = BigInt { neg: false, len: 0, limbs: [0u64; MAX_LIMBS] };

    /// One.
    pub const ONE: BigInt = {
        let mut limbs = [0u64; MAX_LIMBS];
        limbs[0] = 1;
        BigInt { neg: false, len: 1, limbs }
    };

    /// Construct from an unsigned `u128`.
    pub const fn from_u128(n: u128) -> BigInt {
        if n == 0 {
            return BigInt::ZERO;
        }
        let lo = n as u64;
        let hi = (n >> 64) as u64;
        let mut limbs = [0u64; MAX_LIMBS];
        limbs[0] = lo;
        limbs[1] = hi;
        BigInt {
            neg: false,
            len: if hi != 0 { 2 } else { 1 },
            limbs,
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
            let d = BigInt::from_u128((b - b'0') as u128);
            acc = acc.checked_add(d)?;
        }
        Ok(if neg { acc.neg() } else { acc })
    }

    /// Exact conversion to `u128` if non-negative and within `0..=u128::MAX`.
    pub const fn to_u128(self) -> Option<u128> {
        if self.neg || self.len > 2 {
            return None;
        }
        let v = (self.limbs[0] as u128) | ((self.limbs[1] as u128) << 64);
        Some(v)
    }

    /// Exact conversion to `i128` if within `i128::MIN..=i128::MAX`.
    pub const fn to_i128(self) -> Option<i128> {
        if self.len > 2 {
            return None;
        }
        let mag = (self.limbs[0] as u128) | ((self.limbs[1] as u128) << 64);
        if !self.neg {
            if mag <= i128::MAX as u128 {
                Some(mag as i128)
            } else {
                None
            }
        } else {
            let min_mag = 1u128 << 127;
            if mag < min_mag {
                Some(-(mag as i128))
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
        !self.neg && self.len == 1 && self.limbs[0] == 1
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
        bit_len_limbs(&self.limbs, self.len as usize)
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
            match cmp_mag_slice(&self.limbs[..self.len as usize], &rhs.limbs[..rhs.len as usize]) {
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
        let al = self.len as usize;
        let bl = rhs.len as usize;
        let mut out = [0u64; MAX_LIMBS];
        for i in 0..al {
            let ai = self.limbs[i] as u128;
            let mut carry = 0u128;
            for j in 0..bl {
                let prod = ai * (rhs.limbs[j] as u128) + carry;
                let k = i + j;
                if k >= MAX_LIMBS {
                    if prod != 0 {
                        return Err(overflow("bigint mul"));
                    }
                    carry = 0;
                    continue;
                }
                let sum = (out[k] as u128) + (prod & 0xFFFF_FFFF_FFFF_FFFF);
                out[k] = sum as u64;
                carry = (prod >> 64) + (sum >> 64);
            }
            let mut k = i + bl;
            while carry != 0 {
                if k >= MAX_LIMBS {
                    return Err(overflow("bigint mul"));
                }
                let sum = (out[k] as u128) + carry;
                out[k] = sum as u64;
                carry = sum >> 64;
                k += 1;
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
    pub fn gcd(a: BigInt, b: BigInt) -> BigInt {
        let mut x = a.abs();
        let mut y = b.abs();
        while !y.is_zero() {
            let (_, r) = div_rem_mag(&x, &y);
            x = y;
            y = from_parts(false, r);
        }
        x
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_neg(), other.is_neg()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => cmp_mag_slice(&self.limbs[..self.len as usize], &other.limbs[..other.len as usize]),
            (true, true) => cmp_mag_slice(&other.limbs[..other.len as usize], &self.limbs[..self.len as usize]),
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
        let divisor = BigInt::from_u128(CHUNK as u128);
        let mut parts = Vec::new();
        while !cur.is_zero() {
            let (ql, rl) = div_rem_mag(&cur, &divisor);
            parts.push(rl[0]);
            cur = from_parts(false, ql);
        }
        if let Some(&top) = parts.last() {
            write!(f, "{top}")?;
            for &p in parts[..parts.len() - 1].iter().rev() {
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
        assert_eq!(
            f.to_string(),
            "30414093201713378043612608166064768844377641568960512000000000000"
        );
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
}
