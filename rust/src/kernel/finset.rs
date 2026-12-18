//! Finite sets: `Fin[n] = {0, …, n−1}` and `Set[n]`, a subset of `Fin[n]` stored as
//! a bitset of `⌈n/64⌉` words (spec §2.2, §3.4).
//!
//! An index outside `0..n` is reported as `Overflow` (the value does not fit the
//! finite type `Fin[n]`); combining sets over different `n` is `WidthMismatch`.

use super::error::{err, ErrorCode, KResult};
use super::scalar::{count_width, N};

/// The finite type `Fin[n]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fin {
    n: usize,
}

/// An element of `Fin[n]`; obtainable only through a bounds check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Elem {
    index: usize,
    n: usize,
}

impl Elem {
    /// Its index (`< n`).
    pub fn index(self) -> usize {
        self.index
    }
    /// The `n` of the `Fin[n]` it belongs to.
    pub fn set_size(self) -> usize {
        self.n
    }
}

pub(crate) fn index_err<T>(i: usize, n: usize) -> KResult<T> {
    err(ErrorCode::Overflow, format!("index {i} not in Fin[{n}]"))
}

pub(crate) fn size_err<T>(a: usize, b: usize) -> KResult<T> {
    err(ErrorCode::WidthMismatch, format!("carrier size {a} vs {b}"))
}

/// `usize → u128` (lossless on every supported target).
pub(crate) fn wide(n: usize) -> u128 {
    u128::try_from(n).unwrap_or(u128::MAX)
}

impl Fin {
    /// `Fin[n]`.
    pub fn new(n: usize) -> Self {
        Fin { n }
    }
    /// `n`.
    pub fn size(self) -> usize {
        self.n
    }
    /// Does `i` lie in `0..n`?
    pub fn contains(self, i: usize) -> bool {
        i < self.n
    }
    /// Bounds-checked element.
    pub fn elem(self, i: usize) -> KResult<Elem> {
        if self.contains(i) {
            Ok(Elem { index: i, n: self.n })
        } else {
            index_err(i, self.n)
        }
    }
    /// All elements in increasing order (the only quantifier: bounded by `n`).
    pub fn iter(self) -> impl Iterator<Item = Elem> {
        let n = self.n;
        (0..n).map(move |index| Elem { index, n })
    }
}

const WORD: usize = 64;

fn locate(i: usize) -> (usize, u64) {
    let w = i.checked_div(WORD).unwrap_or(0);
    let b = i.checked_rem(WORD).unwrap_or(0);
    let mask = u32::try_from(b).ok().and_then(|b| 1u64.checked_shl(b)).unwrap_or(0);
    (w, mask)
}

/// `Set[n]`: a subset of `Fin[n]`. Bits at positions `≥ n` are always zero.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Set {
    n: usize,
    words: Vec<u64>,
}

impl Set {
    /// `∅ ⊆ Fin[n]`.
    pub fn empty(n: usize) -> Self {
        Set { n, words: vec![0; n.div_ceil(WORD)] }
    }

    /// `Fin[n]` itself.
    pub fn full(n: usize) -> Self {
        let mut s = Self::empty(n);
        for i in 0..n {
            let (w, m) = locate(i);
            if let Some(word) = s.words.get_mut(w) {
                *word |= m;
            }
        }
        s
    }

    /// Build from a list of members.
    pub fn from_members(n: usize, members: &[usize]) -> KResult<Set> {
        let mut s = Set::empty(n);
        for &i in members {
            s.insert(i)?;
        }
        Ok(s)
    }

    /// `n`.
    pub fn universe(&self) -> usize {
        self.n
    }

    fn check(&self, i: usize) -> KResult<(usize, u64)> {
        if i < self.n {
            Ok(locate(i))
        } else {
            index_err(i, self.n)
        }
    }

    fn same_universe(&self, other: &Set) -> KResult<()> {
        if self.n == other.n {
            Ok(())
        } else {
            size_err(self.n, other.n)
        }
    }

    /// Insert `i`.
    pub fn insert(&mut self, i: usize) -> KResult<()> {
        let (w, m) = self.check(i)?;
        if let Some(word) = self.words.get_mut(w) {
            *word |= m;
        }
        Ok(())
    }

    /// Remove `i`.
    pub fn remove(&mut self, i: usize) -> KResult<()> {
        let (w, m) = self.check(i)?;
        if let Some(word) = self.words.get_mut(w) {
            *word &= !m;
        }
        Ok(())
    }

    /// `i ∈ A`.
    pub fn contains(&self, i: usize) -> KResult<bool> {
        let (w, m) = self.check(i)?;
        Ok(self.words.get(w).is_some_and(|word| word & m != 0))
    }

    /// `|A|` as a plain `usize` (≤ n).
    pub fn len(&self) -> usize {
        self.words
            .iter()
            .map(|w| usize::try_from(w.count_ones()).unwrap_or(0))
            .fold(0usize, |a, b| a.saturating_add(b)) // ≤ n, cannot saturate
    }

    /// `|A| : Count[L(n)]`.
    pub fn count(&self) -> KResult<N> {
        N::count(wide(self.len()), count_width(wide(self.n)))
    }

    /// `A = ∅`?
    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    /// `A ⊆ B` (word-parallel).
    pub fn is_subset(&self, other: &Set) -> KResult<bool> {
        self.same_universe(other)?;
        Ok(self.words.iter().zip(&other.words).all(|(a, b)| a & !b == 0))
    }

    fn zip(&self, other: &Set, f: impl Fn(u64, u64) -> u64) -> KResult<Set> {
        self.same_universe(other)?;
        let words = self.words.iter().zip(&other.words).map(|(&a, &b)| f(a, b)).collect();
        Ok(Set { n: self.n, words })
    }

    /// `A ∩ B`.
    pub fn intersection(&self, other: &Set) -> KResult<Set> {
        self.zip(other, |a, b| a & b)
    }

    /// `A ∪ B`.
    pub fn union(&self, other: &Set) -> KResult<Set> {
        self.zip(other, |a, b| a | b)
    }

    /// `A \ B`.
    pub fn difference(&self, other: &Set) -> KResult<Set> {
        self.zip(other, |a, b| a & !b)
    }

    /// `∁A` (within `Fin[n]`).
    pub fn complement(&self) -> Set {
        // full \ self; universes agree by construction.
        Set::full(self.n).difference(self).unwrap_or_else(|_| Set::empty(self.n))
    }

    /// In-place `A ∪= B`.
    pub(crate) fn union_in_place(&mut self, other: &Set) -> KResult<()> {
        self.same_universe(other)?;
        for (a, b) in self.words.iter_mut().zip(&other.words) {
            *a |= b;
        }
        Ok(())
    }

    /// Members in increasing order.
    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.n).filter(move |&i| self.contains(i).unwrap_or(false))
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn fin_elements() {
        let s = Fin::new(3);
        assert_eq!(s.elem(2).unwrap().index(), 2);
        assert_eq!(s.elem(3).unwrap_err().code, ErrorCode::Overflow);
        assert_eq!(s.iter().count(), 3);
        assert_eq!(Fin::new(0).iter().count(), 0);
    }

    #[test]
    fn set_ops_across_word_boundary() {
        let mut a = Set::from_members(130, &[0, 63, 64, 129]).unwrap();
        assert_eq!(a.len(), 4);
        let c = a.count().unwrap();
        assert_eq!((c.value(), c.width()), (4, 8)); // L(130) = clog2(131) = 8
        assert_eq!(a.iter().collect::<Vec<_>>(), vec![0, 63, 64, 129]);
        assert_eq!(a.insert(130).unwrap_err().code, ErrorCode::Overflow);
        assert!(a.is_subset(&Set::full(130)).unwrap());
        assert_eq!(Set::full(130).len(), 130);
        assert_eq!(a.complement().len(), 126);
        a.remove(63).unwrap();
        assert!(!a.contains(63).unwrap());
        assert_eq!(a.is_subset(&Set::empty(5)).unwrap_err().code, ErrorCode::WidthMismatch);
        let b = Set::from_members(130, &[0, 1]).unwrap();
        assert_eq!(a.difference(&b).unwrap().iter().collect::<Vec<_>>(), vec![64, 129]);
    }
}
