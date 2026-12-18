//! Sealed certified types: `Perm[n]`, `Order[n]`, `Order2D[n]` (spec §2.4).
//!
//! * [`Perm`] can only be built by [`Perm::new`], which runs PermCert (no repeated
//!   entry, all entries `< n`).
//! * [`Order`] can only be built by [`Order::order`], which runs POCert
//!   (reflexive, antisymmetric, transitive — transitivity by word-parallel row
//!   inclusion, `~n³/64` word ops). A failed certificate is `CertificateInvalid`
//!   with the witness in the detail.
//! * [`Order2D`] is a pair of `Perm`s; [`Order2D::to_order`] builds the relation and
//!   **runs POCert** (as the spec requires), even though it cannot fail.
//!
//! Holding an `Order` therefore *is* the certificate. Because `n` is a runtime
//! value, the sealing is a private field, not a dependent type (NOT_ENFORCED.md).

use super::error::{cert_err, err, CertDetail, ErrorCode, KResult};
use super::finset::{size_err, wide, Set};
use super::relation::Rel;
use super::scalar::{count_width, N};

/// A permutation of `0..n` that passed PermCert. `p[x]` is the position of `x`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Perm {
    p: Vec<usize>,
}

impl Perm {
    /// PermCert: an `n`-bit seen-set; a repeat or out-of-range entry is `CertificateInvalid`.
    pub fn new(p: Vec<usize>) -> KResult<Perm> {
        let n = p.len();
        let mut seen = Set::empty(n);
        for (i, &x) in p.iter().enumerate() {
            if x >= n || seen.contains(x)? {
                return cert_err(CertDetail::Perm, format!("PermCert: entry {i} = {x} repeated or ≥ {n}"));
            }
            seen.insert(x)?;
        }
        Ok(Perm { p })
    }

    /// The identity permutation.
    pub fn identity(n: usize) -> Perm {
        Perm { p: (0..n).collect() }
    }

    /// `n`.
    pub fn n(&self) -> usize {
        self.p.len()
    }

    /// `σ(x)`.
    pub fn apply(&self, x: usize) -> KResult<usize> {
        match self.p.get(x) {
            Some(&v) => Ok(v),
            None => super::finset::index_err(x, self.p.len()),
        }
    }

    /// The entries.
    pub fn as_slice(&self) -> &[usize] {
        &self.p
    }
}

/// A relation on `Fin[n]` that passed POCert.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Order {
    up: Rel,
    down: Rel,
}

/// POCert. Returns a witness on failure.
fn po_cert(rel: &Rel) -> KResult<()> {
    let n = rel.n();
    for x in 0..n {
        if !rel.get(x, x)? {
            return cert_err(CertDetail::Refl, format!("POCert refl fails: {x} ≰ {x}"));
        }
    }
    for x in 0..n {
        for y in rel.row(x)?.iter() {
            if y != x && rel.get(y, x)? {
                return cert_err(CertDetail::Antisym, format!("POCert antisym fails: {x} ≤ {y} ≤ {x}"));
            }
        }
    }
    for x in 0..n {
        let row_x = rel.row(x)?;
        for y in row_x.iter() {
            let row_y = rel.row(y)?;
            if !row_y.is_subset(row_x)? {
                for z in row_y.iter() {
                    if !row_x.contains(z)? {
                        return cert_err(
                            CertDetail::Trans,
                            format!("POCert trans fails: {x} ≤ {y} ≤ {z} but {x} ≰ {z}"),
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

impl Order {
    /// `order(R)`: run POCert and seal.
    ///
    /// ```
    /// use granum_kernel::{Order, Rel, ErrorCode, CertDetail};
    /// let mut r = Rel::identity(3);
    /// r.insert(0, 1).unwrap();
    /// r.insert(1, 2).unwrap();          // 0 ≤ 1 ≤ 2 but not 0 ≤ 2
    /// let e = Order::order(r).unwrap_err();
    /// assert_eq!(e.code, ErrorCode::CertificateInvalid(CertDetail::Trans));
    /// ```
    ///
    /// The fields are private, so the certificate cannot be forged:
    ///
    /// ```compile_fail
    /// use granum_kernel::{Order, Rel};
    /// let fake = Order { up: Rel::empty(2), down: Rel::empty(2) };
    /// ```
    pub fn order(rel: Rel) -> KResult<Order> {
        po_cert(&rel)?;
        let down = rel.transpose();
        Ok(Order { up: rel, down })
    }

    /// `n`.
    pub fn n(&self) -> usize {
        self.up.n()
    }

    /// The underlying relation.
    pub fn relation(&self) -> &Rel {
        &self.up
    }

    /// `x ≤ y`.
    pub fn le(&self, x: usize, y: usize) -> KResult<bool> {
        self.up.get(x, y)
    }

    /// `x < y`.
    pub fn lt(&self, x: usize, y: usize) -> KResult<bool> {
        let le = self.le(x, y)?;
        Ok(x != y && le)
    }

    /// Up-set `{ y : x ≤ y }`.
    pub fn up_set(&self, x: usize) -> KResult<&Set> {
        self.up.row(x)
    }

    /// Down-set `{ w : w ≤ y }`.
    pub fn down_set(&self, y: usize) -> KResult<&Set> {
        self.down.row(y)
    }

    /// `|[x, y]| : Count[L(n)]` (0 when `x ≰ y`), cost `O(n/64)`.
    pub fn interval_count(&self, x: usize, y: usize) -> KResult<N> {
        self.up_set(x)?.intersection(self.down_set(y)?)?.count()
    }

    /// `height(P) : Count[L(n)]` — the number of elements in a longest chain
    /// (0 for `n = 0`). DP along a linear extension (increasing down-set size),
    /// `h(y) = 1 + max{ h(x) : x < y }`, cost `O(n²)`.
    pub fn height(&self) -> KResult<N> {
        let n = self.n();
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_key(|&y| self.down.row(y).map(Set::len).unwrap_or(0));
        let mut h = vec![0usize; n];
        let mut best = 0usize;
        for &y in &order {
            let mut hy = 0usize;
            for x in self.down.row(y)?.iter() {
                if x != y {
                    hy = hy.max(h.get(x).copied().unwrap_or(0));
                }
            }
            let hy = hy.saturating_add(1); // ≤ n
            if let Some(slot) = h.get_mut(y) {
                *slot = hy;
            }
            best = best.max(hy);
        }
        N::count(wide(best), count_width(wide(n)))
    }
}

/// A *strict* order `<` on `Fin[n]` (irreflexive, transitive, hence asymmetric).
/// Reflexive [`Order`]s and strict orders are different kinds (spec ruling):
/// conversion is explicit ([`Order::to_strict`], [`StrictOrder::to_reflexive`]) and
/// round-trip checked.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct StrictOrder {
    lt: Rel,
}

fn strict_cert(rel: &Rel) -> KResult<()> {
    let n = rel.n();
    for x in 0..n {
        if rel.get(x, x)? {
            return cert_err(CertDetail::Irrefl, format!("strict order not irreflexive: {x} < {x}"));
        }
    }
    for x in 0..n {
        for y in rel.row(x)?.iter() {
            if rel.get(y, x)? {
                return cert_err(CertDetail::Antisym, format!("strict order not asymmetric: {x} < {y} < {x}"));
            }
        }
    }
    for x in 0..n {
        let row_x = rel.row(x)?;
        for y in row_x.iter() {
            let row_y = rel.row(y)?;
            if !row_y.is_subset(row_x)? {
                for z in row_y.iter() {
                    if !row_x.contains(z)? {
                        return cert_err(
                            CertDetail::Trans,
                            format!("strict trans fails: {x} < {y} < {z} but not {x} < {z}"),
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

impl StrictOrder {
    /// Check irreflexivity, asymmetry and transitivity, and seal.
    pub fn strict_order(rel: Rel) -> KResult<StrictOrder> {
        strict_cert(&rel)?;
        Ok(StrictOrder { lt: rel })
    }

    /// `n`.
    pub fn n(&self) -> usize {
        self.lt.n()
    }

    /// The underlying relation `<`.
    pub fn relation(&self) -> &Rel {
        &self.lt
    }

    /// `x < y`.
    pub fn lt(&self, x: usize, y: usize) -> KResult<bool> {
        self.lt.get(x, y)
    }

    /// `to_reflexive`: `≤ = < ∪ Δ`. Total and infallible (spec §2.4): adding the
    /// diagonal to a certified strict order always gives a partial order, so no
    /// re-check is needed; `to_strict(to_reflexive(S)) = S` holds by construction.
    pub fn to_reflexive(&self) -> Order {
        let mut up = self.lt.clone();
        for i in 0..up.n() {
            let _ = up.insert(i, i); // i < n: cannot fail
        }
        let down = up.transpose();
        Order { up, down }
    }
}

impl Order {
    fn strict_rel(&self) -> Rel {
        let mut r = self.up.clone();
        for i in 0..r.n() {
            let _ = r.remove(i, i); // i < n: cannot fail
        }
        r
    }

    /// `to_strict`: `< = ≤ − Δ`. Total and infallible (spec §2.4); the strict part
    /// of a partial order is a strict order, and `to_reflexive(to_strict(P)) = P`.
    pub fn to_strict(&self) -> StrictOrder {
        StrictOrder { lt: self.strict_rel() }
    }
}

/// The checked claim `conv_pair(P, S)` (spec §2.4, §4.1): a separately supplied
/// `Order` and `StrictOrder` are conversions of each other, i.e.
/// `S[i][j] = P[i][j]` for `i ≠ j`, `P[i][i] = 1`, `S[i][i] = 0` (n² bit tests).
/// Size mismatch is `WidthMismatch`; any other failure is `CertificateInvalid[roundtrip]`.
pub fn conv_pair(p: &Order, s: &StrictOrder) -> KResult<()> {
    if p.n() != s.lt.n() {
        return size_err(p.n(), s.lt.n());
    }
    if p.strict_rel() != s.lt {
        return cert_err(CertDetail::Roundtrip, "conv_pair: S ≠ P − Δ");
    }
    Ok(())
}

/// A dynamically-typed order value (e.g. parsed from a suite file). Statically,
/// passing a `StrictOrder` or `Rel` where `&Order` is required does not compile:
///
/// ```compile_fail
/// use granum_kernel::{Order, Rel, StrictOrder};
/// fn needs(_: &Order) {}
/// let s = StrictOrder::strict_order(Rel::empty(2)).unwrap();
/// needs(&s);
/// ```
///
/// At run time the same rule is [`AnyOrder::require_order`] → `UncertifiedOrder` (§7).
#[derive(Debug, Clone)]
pub enum AnyOrder {
    /// A certified reflexive order.
    Reflexive(Order),
    /// A certified strict order (must be converted explicitly with `to_reflexive`).
    Strict(StrictOrder),
    /// A relation with no order certificate.
    Uncertified(Rel),
}

impl AnyOrder {
    /// The `Order` if this is one; a `StrictOrder` or bare `Rel` is `UncertifiedOrder`
    /// (no implicit `<`/`≤` conversion).
    pub fn require_order(&self) -> KResult<&Order> {
        match self {
            AnyOrder::Reflexive(o) => Ok(o),
            AnyOrder::Strict(_) => {
                err(ErrorCode::UncertifiedOrder, "a StrictOrder was given where an Order is required; use to_reflexive")
            }
            AnyOrder::Uncertified(_) => {
                err(ErrorCode::UncertifiedOrder, "an uncertified Rel was given where an Order is required")
            }
        }
    }
}

/// `Order2D[n]`: `x ≤ y` iff `σ(x) ≤ σ(y)` and `τ(x) ≤ τ(y)`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Order2D {
    s: Perm,
    t: Perm,
}

impl Order2D {
    /// From two certified permutations of the same `n` (else `WidthMismatch`).
    pub fn new(s: Perm, t: Perm) -> KResult<Order2D> {
        if s.n() != t.n() {
            return size_err(s.n(), t.n());
        }
        Ok(Order2D { s, t })
    }

    /// `n`.
    pub fn n(&self) -> usize {
        self.s.n()
    }

    /// `x ≤ y`.
    pub fn le(&self, x: usize, y: usize) -> KResult<bool> {
        Ok(self.s.apply(x)? <= self.s.apply(y)? && self.t.apply(x)? <= self.t.apply(y)?)
    }

    /// `to_order : Order2D[n] → Order[n]`; builds the relation (`O(n²)`) and runs POCert.
    pub fn to_order(&self) -> KResult<Order> {
        let n = self.n();
        let (s, t) = (self.s.as_slice(), self.t.as_slice());
        let mut rel = Rel::empty(n);
        for (x, (&sx, &tx)) in s.iter().zip(t).enumerate() {
            for (y, (&sy, &ty)) in s.iter().zip(t).enumerate() {
                if sx <= sy && tx <= ty {
                    rel.insert(x, y)?;
                }
            }
        }
        Order::order(rel)
    }

    /// Height in `O(n log n)`: longest increasing subsequence of `τ` read in `σ`-order.
    pub fn height(&self) -> KResult<N> {
        let n = self.n();
        let mut by_s = vec![0usize; n];
        for (x, &sx) in self.s.as_slice().iter().enumerate() {
            if let Some(slot) = by_s.get_mut(sx) {
                *slot = x;
            }
        }
        let mut tails: Vec<usize> = Vec::new();
        for &x in &by_s {
            let v = self.t.apply(x)?;
            let i = tails.partition_point(|&t| t < v);
            match tails.get_mut(i) {
                Some(t) => *t = v,
                None => tails.push(v),
            }
        }
        N::count(wide(tails.len()), count_width(wide(n)))
    }

    /// `|[x, y]|` from coordinates in `O(n)`.
    pub fn interval_count(&self, x: usize, y: usize) -> KResult<N> {
        let (sx, tx, sy, ty) = (self.s.apply(x)?, self.t.apply(x)?, self.s.apply(y)?, self.t.apply(y)?);
        let c = self
            .s
            .as_slice()
            .iter()
            .zip(self.t.as_slice())
            .filter(|(&sz, &tz)| sx <= sz && sz <= sy && tx <= tz && tz <= ty)
            .count();
        N::count(wide(c), count_width(wide(self.n())))
    }
}

#[cfg(test)]
#[allow(clippy::indexing_slicing, clippy::arithmetic_side_effects, clippy::cast_possible_truncation)]
mod tests {
    use super::*;

    fn o2(s: Vec<usize>, t: Vec<usize>) -> Order2D {
        Order2D::new(Perm::new(s).unwrap(), Perm::new(t).unwrap()).unwrap()
    }

    #[test]
    fn rejects_non_transitive() {
        let r = Rel::from_pairs(3, &[(0, 0), (1, 1), (2, 2), (0, 1), (1, 2)]).unwrap();
        let e = Order::order(r).unwrap_err();
        assert_eq!(e.code, ErrorCode::CertificateInvalid(CertDetail::Trans));
        assert!(e.detail.contains("0 ≤ 1 ≤ 2"), "{}", e.detail);
    }

    #[test]
    fn rejects_non_reflexive_and_non_antisymmetric() {
        let e = Order::order(Rel::from_pairs(2, &[(0, 0)]).unwrap()).unwrap_err();
        assert_eq!(e.code, ErrorCode::CertificateInvalid(CertDetail::Refl));
        let mut r = Rel::identity(2);
        r.insert(0, 1).unwrap();
        r.insert(1, 0).unwrap();
        let e = Order::order(r).unwrap_err();
        assert_eq!(e.code, ErrorCode::CertificateInvalid(CertDetail::Antisym));
    }

    #[test]
    fn divisibility_order() {
        let mut r = Rel::empty(6);
        for a in 1..=6usize {
            for b in 1..=6usize {
                if b % a == 0 {
                    r.insert(a - 1, b - 1).unwrap();
                }
            }
        }
        let po = Order::order(r).unwrap();
        assert_eq!(po.height().unwrap().value(), 3); // 1 | 2 | 4
        assert_eq!(po.interval_count(0, 5).unwrap().value(), 4); // [1,6] = {1,2,3,6}
        assert_eq!(po.interval_count(1, 2).unwrap().value(), 0);
    }

    /// Spec example 3.
    #[test]
    fn spec_example_3() {
        let t = o2(vec![0, 1, 2, 3], vec![1, 0, 3, 2]);
        let p = t.to_order().unwrap();
        let want = Rel::from_matrix(&[
            vec![true, false, true, true],
            vec![false, true, true, true],
            vec![false, false, true, false],
            vec![false, false, false, true],
        ])
        .unwrap();
        assert_eq!(p.relation(), &want);
        let h = p.height().unwrap();
        assert_eq!((h.value(), h.width()), (2, 3)); // Count[3] as in the spec
        assert_eq!(t.height().unwrap().value(), 2);
        assert_eq!(t.interval_count(0, 2).unwrap().value(), 2);
        assert_eq!(p.interval_count(0, 3).unwrap().value(), 2);
        assert_eq!(t.interval_count(0, 1).unwrap().value(), 0);
        assert_eq!(o2(vec![0, 1, 2, 3, 4], vec![0, 1, 2, 3, 4]).height().unwrap().value(), 5);
        assert_eq!(o2(vec![0, 1, 2, 3, 4], vec![4, 3, 2, 1, 0]).to_order().unwrap().height().unwrap().value(), 1);
        assert_eq!(o2(vec![], vec![]).height().unwrap().value(), 0);
    }

    #[test]
    fn strict_and_reflexive_kinds() {
        // Kernel orders are reflexive; a strict relation must be converted explicitly.
        let lt = Rel::from_pairs(3, &[(0, 1), (1, 2), (0, 2)]).unwrap();
        assert_eq!(Order::order(lt.clone()).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Refl));
        let s = StrictOrder::strict_order(lt.clone()).unwrap();
        let o = s.to_reflexive();
        assert!(o.le(1, 1).unwrap() && o.lt(0, 2).unwrap());
        assert_eq!(o.to_strict(), s);
        assert_eq!(o.to_strict().to_reflexive(), o);
        let bad = Rel::from_pairs(2, &[(0, 0)]).unwrap();
        assert_eq!(StrictOrder::strict_order(bad).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Irrefl));
        let cyc = Rel::from_pairs(2, &[(0, 1), (1, 0)]).unwrap();
        assert_eq!(
            StrictOrder::strict_order(cyc).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::Antisym)
        );
    }

    #[test]
    fn strict_where_order_required() {
        let s = StrictOrder::strict_order(Rel::from_pairs(2, &[(0, 1)]).unwrap()).unwrap();
        let un = ErrorCode::UncertifiedOrder;
        assert_eq!(AnyOrder::Strict(s.clone()).require_order().unwrap_err().code, un);
        assert_eq!(AnyOrder::Uncertified(Rel::empty(2)).require_order().unwrap_err().code, un);
        assert!(AnyOrder::Reflexive(s.to_reflexive()).require_order().is_ok());
    }

    #[test]
    fn conv_pair_claim() {
        let p = Order::order(Rel::from_pairs(3, &[(0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (0, 2)]).unwrap()).unwrap();
        conv_pair(&p, &p.to_strict()).unwrap();
        // S misses the pair 0 < 2: not P − Δ.
        let s = StrictOrder::strict_order(Rel::from_pairs(3, &[(0, 1)]).unwrap()).unwrap();
        assert_eq!(conv_pair(&p, &s).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Roundtrip));
        let s2 = StrictOrder::strict_order(Rel::empty(2)).unwrap();
        assert_eq!(conv_pair(&p, &s2).unwrap_err().code, ErrorCode::WidthMismatch);
    }

    #[test]
    fn perm_cert() {
        assert_eq!(Perm::new(vec![0, 0]).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Perm));
        assert_eq!(Perm::new(vec![0, 2]).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Perm));
        let e = Order2D::new(Perm::identity(1), Perm::identity(2)).unwrap_err();
        assert_eq!(e.code, ErrorCode::WidthMismatch);
    }

    /// Pseudo-random 2D orders: fast paths agree with the generic certified Order.
    #[test]
    fn two_d_agrees_with_generic() {
        let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for n in [1usize, 2, 7, 30, 70, 130] {
            let mut perm = || {
                let mut v: Vec<usize> = (0..n).collect();
                for i in (1..n).rev() {
                    let j = (next() % (i as u64 + 1)) as usize;
                    v.swap(i, j);
                }
                v
            };
            let (s, t) = (perm(), perm());
            let d = o2(s, t);
            let po = d.to_order().unwrap();
            assert_eq!(d.height().unwrap().value(), po.height().unwrap().value());
            for x in 0..n.min(10) {
                for y in 0..n.min(10) {
                    assert_eq!(d.interval_count(x, y).unwrap().value(), po.interval_count(x, y).unwrap().value());
                    assert_eq!(d.le(x, y).unwrap(), po.le(x, y).unwrap());
                }
            }
        }
    }
}
