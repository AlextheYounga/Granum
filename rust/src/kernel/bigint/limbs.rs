//! Fixed-capacity limb arithmetic: reads/writes, magnitude add/sub, and shifts.

use core::cmp::Ordering;

use crate::kernel::error::{overflow, KResult};

use super::{BigInt, LOW_MASK, MAX_LIMBS};

/// Safe limb read returning `0` when out of bounds.
#[inline]
pub(super) fn limb_at(limbs: &[u64], i: usize) -> u64 {
    limbs.get(i).copied().unwrap_or(0)
}

/// Safe limb write (no-op when out of bounds).
#[inline]
pub(super) fn set_limb(limbs: &mut [u64; MAX_LIMBS], i: usize, val: u64) {
    if let Some(slot) = limbs.get_mut(i) {
        *slot = val;
    }
}

/// Extract the low 64 bits of a `u128` without narrowing `as` casts.
#[inline]
pub(super) fn low_u64(x: u128) -> u64 {
    u64::try_from(x & LOW_MASK).unwrap_or(0)
}

/// Extract the high 64 bits of a `u128` without narrowing `as` casts.
#[inline]
pub(super) fn high_u64(x: u128) -> u64 {
    u64::try_from(x.wrapping_shr(64)).unwrap_or(0)
}

/// Effective limb count (stripping leading zero limbs).
pub(super) fn effective_len(limbs: &[u64], max_len: usize) -> usize {
    let mut n = max_len.min(limbs.len());
    while n > 0 && limb_at(limbs, n.saturating_sub(1)) == 0 {
        n = n.saturating_sub(1);
    }
    n
}

/// Compare two unsigned limb slices (arbitrary length, ignoring leading zeros).
pub(super) fn cmp_mag_slice(a: &[u64], b: &[u64]) -> Ordering {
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
pub(super) fn from_parts(neg: bool, limbs: [u64; MAX_LIMBS]) -> BigInt {
    let len = effective_len(&limbs, MAX_LIMBS);
    BigInt { neg: if len == 0 { false } else { neg }, len: u8::try_from(len).unwrap_or(0), limbs }
}

/// Add magnitudes `a + b`, returning `Overflow` if the sum exceeds `MAX_LIMBS`.
pub(super) fn add_mag(a: &BigInt, b: &BigInt) -> KResult<[u64; MAX_LIMBS]> {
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
pub(super) fn sub_mag(a: &BigInt, b: &BigInt) -> [u64; MAX_LIMBS] {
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
pub(super) fn bit_len_limbs(limbs: &[u64], len: usize) -> usize {
    if len == 0 {
        return 0;
    }
    let top = limb_at(limbs, len.saturating_sub(1));
    let lz = usize::try_from(top.leading_zeros()).unwrap_or(64);
    len.saturating_sub(1).saturating_mul(64).saturating_add(64usize.saturating_sub(lz))
}

/// Shift a magnitude one bit left, bringing in `incoming`, and refresh `mag_len`.
pub(super) fn shift_mag_left(mag: &mut [u64; MAX_LIMBS], mag_len: &mut usize, incoming: u64) {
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
pub(super) fn subtract_mag_in_place(mag: &mut [u64; MAX_LIMBS], den: &BigInt, den_len: usize, sub_len: usize) {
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
