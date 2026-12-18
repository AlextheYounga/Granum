//! `Rel[n]`: binary relations on `Fin[n]` as an `n×n` bit matrix (row `i` is the
//! [`Set`] `{ j : i R j }`). Spec §2.4, §3.4: `R∘S`, `Rᵀ`, `R∪S`, `R∩S`,
//! `closure(R)` (Warshall, `n³/64` word operations).

use super::error::KResult;
use super::finset::{index_err, size_err, Set};

/// A relation `R ⊆ Fin[n] × Fin[n]`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Rel {
    n: usize,
    rows: Vec<Set>,
}

impl Rel {
    /// The empty relation.
    pub fn empty(n: usize) -> Self {
        Rel { n, rows: (0..n).map(|_| Set::empty(n)).collect() }
    }

    /// The identity relation.
    pub fn identity(n: usize) -> Self {
        let mut r = Self::empty(n);
        for i in 0..n {
            let _ = r.insert(i, i); // i < n
        }
        r
    }

    /// From a list of pairs.
    pub fn from_pairs(n: usize, pairs: &[(usize, usize)]) -> KResult<Self> {
        let mut r = Self::empty(n);
        for &(x, y) in pairs {
            r.insert(x, y)?;
        }
        Ok(r)
    }

    /// From a 0/1 matrix (row-major); a non-square matrix is `WidthMismatch`.
    pub fn from_matrix(m: &[Vec<bool>]) -> KResult<Self> {
        let n = m.len();
        let mut r = Self::empty(n);
        for (i, row) in m.iter().enumerate() {
            if row.len() != n {
                return size_err(row.len(), n);
            }
            for (j, &b) in row.iter().enumerate() {
                if b {
                    r.insert(i, j)?;
                }
            }
        }
        Ok(r)
    }

    /// `n`.
    pub fn n(&self) -> usize {
        self.n
    }

    fn row_mut(&mut self, x: usize) -> KResult<&mut Set> {
        let n = self.n;
        match self.rows.get_mut(x) {
            Some(r) => Ok(r),
            None => index_err(x, n),
        }
    }

    /// Row `x`: `{ y : x R y }`.
    pub fn row(&self, x: usize) -> KResult<&Set> {
        match self.rows.get(x) {
            Some(r) => Ok(r),
            None => index_err(x, self.n),
        }
    }

    /// Add `(x, y)`.
    pub fn insert(&mut self, x: usize, y: usize) -> KResult<()> {
        self.row_mut(x)?.insert(y)
    }

    /// Remove `(x, y)`.
    pub fn remove(&mut self, x: usize, y: usize) -> KResult<()> {
        self.row_mut(x)?.remove(y)
    }

    /// `x R y`.
    pub fn get(&self, x: usize, y: usize) -> KResult<bool> {
        self.row(x)?.contains(y)
    }

    fn same(&self, o: &Rel) -> KResult<()> {
        if self.n == o.n {
            Ok(())
        } else {
            size_err(self.n, o.n)
        }
    }

    /// `Rᵀ`.
    pub fn transpose(&self) -> Rel {
        let mut t = Rel::empty(self.n);
        for (x, row) in self.rows.iter().enumerate() {
            for y in row.iter() {
                let _ = t.insert(y, x); // both < n
            }
        }
        t
    }

    /// `R ∪ S`.
    pub fn union(&self, o: &Rel) -> KResult<Rel> {
        self.same(o)?;
        let rows = self.rows.iter().zip(&o.rows).map(|(a, b)| a.union(b)).collect::<KResult<_>>()?;
        Ok(Rel { n: self.n, rows })
    }

    /// `R ∩ S`.
    pub fn intersection(&self, o: &Rel) -> KResult<Rel> {
        self.same(o)?;
        let rows = self.rows.iter().zip(&o.rows).map(|(a, b)| a.intersection(b)).collect::<KResult<_>>()?;
        Ok(Rel { n: self.n, rows })
    }

    /// `R ∘ S = { (x, z) : ∃y. x R y ∧ y S z }` (relational composition, R first).
    pub fn compose(&self, s: &Rel) -> KResult<Rel> {
        self.same(s)?;
        let mut out = Rel::empty(self.n);
        for (x, row) in self.rows.iter().enumerate() {
            for y in row.iter() {
                let sy = s.row(y)?;
                out.row_mut(x)?.union_in_place(sy)?;
            }
        }
        Ok(out)
    }

    /// Transitive closure (Warshall): for each `k`, every row containing `k`
    /// absorbs row `k`.
    pub fn closure(&self) -> Rel {
        let mut r = self.clone();
        for k in 0..self.n {
            let Some(rk) = r.rows.get(k).cloned() else { continue };
            for row in r.rows.iter_mut() {
                if row.contains(k).unwrap_or(false) {
                    let _ = row.union_in_place(&rk); // same n
                }
            }
        }
        r
    }

    /// Number of pairs.
    pub fn len(&self) -> usize {
        self.rows.iter().fold(0usize, |a, r| a.saturating_add(r.len())) // ≤ n²
    }

    /// Is `R = ∅`?
    pub fn is_empty(&self) -> bool {
        self.rows.iter().all(Set::is_empty)
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use crate::kernel::error::ErrorCode;

    #[test]
    fn basic_ops() {
        let r = Rel::from_pairs(3, &[(0, 1), (1, 2)]).unwrap();
        assert!(r.get(0, 1).unwrap() && !r.get(1, 0).unwrap());
        assert!(r.transpose().get(1, 0).unwrap());
        assert_eq!(r.len(), 2);
        assert_eq!(Rel::identity(4).len(), 4);
        assert_eq!(Rel::from_pairs(3, &[(0, 3)]).unwrap_err().code, ErrorCode::Overflow);
        let rr = r.compose(&r).unwrap();
        assert_eq!(rr, Rel::from_pairs(3, &[(0, 2)]).unwrap());
        let c = r.closure();
        assert_eq!(c, Rel::from_pairs(3, &[(0, 1), (1, 2), (0, 2)]).unwrap());
        assert_eq!(r.union(&rr).unwrap(), c);
        assert!(r.intersection(&rr).unwrap().is_empty());
        let m = Rel::from_matrix(&[vec![true, false], vec![true, true]]).unwrap();
        assert!(m.get(1, 0).unwrap() && !m.get(0, 1).unwrap());
    }
}
