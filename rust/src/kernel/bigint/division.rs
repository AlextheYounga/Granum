//! Unsigned magnitude division: quotient and remainder for [`super::BigInt`].

use core::cmp::Ordering;

use super::limbs::{
    bit_len_limbs, cmp_mag_slice, effective_len, limb_at, low_u64, set_limb, shift_mag_left, subtract_mag_in_place,
};
use super::{BigInt, MAX_LIMBS};

/// Unsigned long division `num / den` returning `(quotient, remainder)`.
/// Caller guarantees `den` is nonzero.
pub(super) fn div_rem_mag(num: &BigInt, den: &BigInt) -> ([u64; MAX_LIMBS], [u64; MAX_LIMBS]) {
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
pub(super) fn div_rem_single_limb(
    num: &BigInt,
    num_len: usize,
    divisor_limb: u64,
) -> ([u64; MAX_LIMBS], [u64; MAX_LIMBS]) {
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
pub(super) fn div_rem_binary_long(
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
