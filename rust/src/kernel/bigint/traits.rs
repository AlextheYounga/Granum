//! Ordering, conversion and decimal display for [`BigInt`].

use core::cmp::Ordering;
use core::fmt;

use super::division::div_rem_mag;
use super::limbs::{cmp_mag_slice, from_parts, limb_at};
use super::BigInt;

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
