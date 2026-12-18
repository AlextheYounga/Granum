//! `MSet[n,w]`: multisets over `Fin[n]` as count vectors with declared
//! multiplicity width `w` (each count ≤ 2^w − 1). Spec §3.4:
//! `A ⊎ B : MSet[n, w+1]`, `size : Count[w + clog2 n]`.

use super::error::{err, ErrorCode, KResult};
use super::finset::{index_err, size_err, wide, Fin, Set};
use super::scalar::{clog2, n_limit, MAX_WIDTH, N};

/// A multiset over `Fin[n]` with multiplicity width `w`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MSet {
    counts: Vec<u128>,
    w: u32,
}

impl MSet {
    /// The empty multiset over `base` with multiplicity width `w`.
    pub fn empty(base: Fin, w: u32) -> KResult<Self> {
        n_limit(w)?;
        Ok(MSet { counts: vec![0; base.size()], w })
    }

    /// From an explicit count vector (its length declares `n`); counts must fit `w`.
    pub fn from_counts(counts: Vec<u128>, w: u32) -> KResult<Self> {
        let lim = n_limit(w)?;
        if let Some(c) = counts.iter().find(|&&c| c > lim) {
            return err(ErrorCode::Overflow, format!("multiplicity {c} exceeds {w}-bit width"));
        }
        Ok(MSet { counts, w })
    }

    /// The carrier `Fin[n]`.
    pub fn base(&self) -> Fin {
        Fin::new(self.counts.len())
    }

    /// Declared multiplicity width.
    pub fn width(&self) -> u32 {
        self.w
    }

    /// The count vector.
    pub fn counts(&self) -> &[u128] {
        &self.counts
    }

    /// Multiplicity of `i`.
    pub fn count(&self, i: usize) -> KResult<u128> {
        match self.counts.get(i) {
            Some(&c) => Ok(c),
            None => index_err(i, self.counts.len()),
        }
    }

    /// Add `k` copies of `i` within the declared width (else `Overflow`).
    pub fn insert(&mut self, index: usize, copies: u128) -> KResult<()> {
        let limit = n_limit(self.w)?;
        let len = self.counts.len();
        let Some(slot) = self.counts.get_mut(index) else { return index_err(index, len) };
        match slot.checked_add(copies) {
            Some(new_count) if new_count <= limit => {
                *slot = new_count;
                Ok(())
            }
            _ => err(ErrorCode::Overflow, format!("multiplicity of {index} exceeds {}-bit width", self.w)),
        }
    }

    /// Remove `k` copies of `i`; removing more than present leaves the grain N (`NotInGrain`).
    pub fn remove(&mut self, index: usize, copies: u128) -> KResult<()> {
        let len = self.counts.len();
        let Some(slot) = self.counts.get_mut(index) else { return index_err(index, len) };
        match slot.checked_sub(copies) {
            Some(new_count) => {
                *slot = new_count;
                Ok(())
            }
            None => err(ErrorCode::NotInGrain, format!("removing {copies} copies of {index} from {slot}")),
        }
    }

    /// `size : Count[w + clog2 n]` (exact by the width rule; syntactic width > `MAX_WIDTH` is `Overflow`).
    pub fn size(&self) -> KResult<N> {
        let total = self
            .counts
            .iter()
            .try_fold(0u128, |a, &c| a.checked_add(c))
            .ok_or_else(|| super::error::overflow("multiset size"))?;
        let w = self.w.saturating_add(clog2(wide(self.counts.len())));
        if w > MAX_WIDTH {
            return err(ErrorCode::Overflow, format!("multiset size width {w} exceeds {MAX_WIDTH}"));
        }
        N::count(total, w.max(1))
    }

    fn same(&self, o: &MSet) -> KResult<()> {
        if self.counts.len() != o.counts.len() {
            return size_err(self.counts.len(), o.counts.len());
        }
        Ok(())
    }

    /// `A ⊎ B : MSet[n, max(w1,w2)+1]` (counts add; exact by the width rule).
    pub fn sum(&self, o: &MSet) -> KResult<MSet> {
        self.same(o)?;
        let w = self.w.max(o.w).saturating_add(1);
        if w > MAX_WIDTH {
            return Err(super::error::overflow("multiset sum width exceeds MAX_WIDTH"));
        }
        let counts = self
            .counts
            .iter()
            .zip(&o.counts)
            .map(|(&a, &b)| a.checked_add(b).ok_or_else(|| super::error::overflow("multiset sum")))
            .collect::<KResult<Vec<u128>>>()?;
        MSet::from_counts(counts, w)
    }

    /// Union (pointwise max), width `max(w1,w2)`.
    pub fn union(&self, o: &MSet) -> KResult<MSet> {
        self.same(o)?;
        let counts = self.counts.iter().zip(&o.counts).map(|(&a, &b)| a.max(b)).collect();
        MSet::from_counts(counts, self.w.max(o.w))
    }

    /// Intersection (pointwise min), width `max(w1,w2)`.
    pub fn intersection(&self, o: &MSet) -> KResult<MSet> {
        self.same(o)?;
        let counts = self.counts.iter().zip(&o.counts).map(|(&a, &b)| a.min(b)).collect();
        MSet::from_counts(counts, self.w.max(o.w))
    }

    /// `A ≤ B` pointwise.
    pub fn is_submultiset(&self, o: &MSet) -> KResult<bool> {
        self.same(o)?;
        Ok(self.counts.iter().zip(&o.counts).all(|(a, b)| a <= b))
    }

    /// The support `{ i : count(i) > 0 } : Set[n]`.
    pub fn support(&self) -> Set {
        let mut s = Set::empty(self.counts.len());
        for (i, &c) in self.counts.iter().enumerate() {
            if c > 0 {
                let _ = s.insert(i); // i < n
            }
        }
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_and_width_rules() {
        let mut a = MSet::empty(Fin::new(3), 3).unwrap();
        a.insert(0, 2).unwrap();
        a.insert(2, 5).unwrap();
        assert_eq!(a.insert(2, 3).unwrap_err().code, ErrorCode::Overflow); // 8 > 7
        let s = a.size().unwrap();
        assert_eq!((s.value(), s.width()), (7, 5)); // w + clog2(3) = 3 + 2
        assert_eq!(a.remove(0, 3).unwrap_err().code, ErrorCode::NotInGrain);
        assert_eq!(a.insert(3, 1).unwrap_err().code, ErrorCode::Overflow);
        let b = MSet::from_counts(vec![1, 1, 6], 3).unwrap();
        let ab = a.sum(&b).unwrap();
        assert_eq!((ab.counts(), ab.width()), (&[3u128, 1, 11][..], 4));
        assert_eq!(a.union(&b).unwrap().counts(), &[2, 1, 6]);
        assert_eq!(a.intersection(&b).unwrap().counts(), &[1, 0, 5]);
        assert!(a.intersection(&b).unwrap().is_submultiset(&a).unwrap());
        assert_eq!(a.support().iter().collect::<Vec<_>>(), vec![0, 2]);
        assert_eq!(MSet::from_counts(vec![8], 3).unwrap_err().code, ErrorCode::Overflow);
    }

    /// Regression: syntactic width overflow in MSet::size is Overflow, never silently clamped.
    #[test]
    fn size_width_overflow_not_clamped() {
        let m = MSet::empty(Fin::new(4), 127).unwrap();
        // Spec-derived width is 127 + clog2(4) = 129 > MAX_WIDTH (128).
        assert_eq!(m.size().unwrap_err().code, ErrorCode::Overflow);
    }
}
