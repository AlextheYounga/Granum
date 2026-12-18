//! Order-theoretic and causal-set functions built on certified [`Order`]s
//! (library, not kernel). Every function takes `&Order`, so an uncertified
//! relation cannot be passed (the spec's `UncertifiedOrder` is a compile error
//! here). Exponential enumerations declare explicit size caps and return
//! `Overflow` beyond them.

use crate::kernel::error::{cert_err, err, overflow, CertDetail, ErrorCode, KResult};
use crate::kernel::finset::Set;
use crate::kernel::order::Order;
use crate::kernel::relation::Rel;
use crate::library::rat::Rat;

/// Cap for `2^n` enumerations (subsets, antichains, linear extensions).
pub const SUBSET_CAP: usize = 24;
/// Cap for `n!` enumerations (automorphisms).
pub const PERM_CAP: usize = 10;

fn lt(p: &Order, x: usize, y: usize) -> bool {
    p.lt(x, y).unwrap_or(false)
}

/// Strict pairs `x < y`, in row-major order.
pub fn pairs(p: &Order) -> Vec<(usize, usize)> {
    let n = p.n();
    (0..n).flat_map(|x| (0..n).map(move |y| (x, y))).filter(|&(x, y)| lt(p, x, y)).collect()
}

/// `{ z : x < z < y }` (exclusive interval).
pub fn interior(p: &Order, lower: usize, upper: usize) -> KResult<Set> {
    let n = p.n();
    let mut interval = p.up_set(lower)?.intersection(p.down_set(upper)?)?;
    if interval.contains(lower)? {
        interval.remove(lower)?;
    }
    if upper < n && interval.contains(upper)? {
        interval.remove(upper)?;
    }
    Ok(interval)
}

/// Links (covering pairs): `x < y` with empty interior.
pub fn links(p: &Order) -> KResult<Vec<(usize, usize)>> {
    let mut out = Vec::new();
    for (x, y) in pairs(p) {
        if interior(p, x, y)?.is_empty() {
            out.push((x, y));
        }
    }
    Ok(out)
}

/// Number of pairs `x < y` with exactly `k` interior elements.
pub fn nint(p: &Order, k: usize) -> KResult<usize> {
    let mut c = 0usize;
    for (x, y) in pairs(p) {
        if interior(p, x, y)?.len() == k {
            c = c.saturating_add(1); // ≤ n²
        }
    }
    Ok(c)
}

/// Benincasa–Dowker 2D action `n − 2N₁ + 4N₂ − 2N₃` (with `N_{k+1} = nint(k)`).
pub fn bd_action(p: &Order) -> KResult<i128> {
    let i = |k: usize| -> KResult<i128> { i128::try_from(nint(p, k)?).map_err(|_| overflow("bd_action")) };
    let n = i128::try_from(p.n()).map_err(|_| overflow("bd_action"))?;
    let t = |a: i128, m: i128| a.checked_mul(m).ok_or_else(|| overflow("bd_action"));
    n.checked_sub(t(i(0)?, 2)?)
        .and_then(|v| v.checked_add(t(i(1).ok()?, 4).ok()?))
        .and_then(|v| v.checked_sub(t(i(2).ok()?, 2).ok()?))
        .ok_or_else(|| overflow("bd_action"))
}

/// Minimal elements.
pub fn minimal(p: &Order) -> Vec<usize> {
    let n = p.n();
    (0..n).filter(|&v| !(0..n).any(|u| lt(p, u, v))).collect()
}

/// Maximal elements.
pub fn maximal(p: &Order) -> Vec<usize> {
    let n = p.n();
    (0..n).filter(|&v| !(0..n).any(|u| lt(p, v, u))).collect()
}

/// The dual order `≥`, re-certified.
pub fn reverse(p: &Order) -> KResult<Order> {
    Order::order(p.relation().transpose())
}

/// Breadth-first search over alternating paths from `root` in the strict
/// comparability bipartite graph; returns the first free right vertex reached
/// together with the parent map for the walk back to `root`.
fn bfs_free_end(p: &Order, match_of: &[Option<usize>], root: usize) -> Option<(usize, Vec<Option<usize>>)> {
    let n = match_of.len();
    let mut parent: Vec<Option<usize>> = vec![None; n]; // right v → left u that reached it
    let mut seen = vec![false; n];
    let mut queue = vec![root];
    let mut head = 0usize;
    while let Some(&u) = queue.get(head) {
        head = head.saturating_add(1);
        for v in 0..n {
            if lt(p, u, v) && !seen.get(v).copied().unwrap_or(true) {
                if let Some(s) = seen.get_mut(v) {
                    *s = true;
                }
                if let Some(slot) = parent.get_mut(v) {
                    *slot = Some(u);
                }
                match match_of.get(v).copied().flatten() {
                    None => return Some((v, parent)),
                    Some(w) => queue.push(w),
                }
            }
        }
    }
    None
}

/// Augment the matching along the alternating path recorded in `parent`, from
/// `free_end` back to `root` (each step moves to a strictly earlier BFS layer).
fn augment(match_of: &mut [Option<usize>], root: usize, free_end: usize, parent: &[Option<usize>]) {
    let n = match_of.len();
    let mut v_opt = Some(free_end);
    let mut guard = 0usize;
    while let Some(v) = v_opt {
        guard = guard.saturating_add(1);
        if guard > n {
            break; // unreachable bound: a path has ≤ n right vertices
        }
        let Some(u) = parent.get(v).copied().flatten() else { break };
        let prev = (0..n).find(|&v2| match_of.get(v2).copied().flatten() == Some(u));
        if let Some(slot) = match_of.get_mut(v) {
            *slot = Some(u);
        }
        if let Some(pv) = prev {
            if let Some(slot) = match_of.get_mut(pv) {
                *slot = None;
            }
        }
        v_opt = if u == root { None } else { prev };
    }
}

/// Width (largest antichain) by Dilworth: `n − maximum matching` in the strict
/// comparability bipartite graph (Kuhn's augmenting paths, iterative, `O(n³)`).
pub fn width(p: &Order) -> usize {
    let n = p.n();
    let mut match_of: Vec<Option<usize>> = vec![None; n]; // right vertex → left vertex
    let mut matched = 0usize;
    for root in 0..n {
        if let Some((free_end, parent)) = bfs_free_end(p, &match_of, root) {
            augment(&mut match_of, root, free_end, &parent);
            matched = matched.saturating_add(1);
        }
    }
    n.saturating_sub(matched)
}

/// Ordering fraction `R / C(n,2)` (`n ≥ 2`, else `DivisionByZero`).
pub fn ordering_fraction(p: &Order) -> KResult<Rat> {
    let n = i128::try_from(p.n()).map_err(|_| overflow("ordering_fraction"))?;
    let r = i128::try_from(pairs(p).len()).map_err(|_| overflow("ordering_fraction"))?;
    let den = n.checked_mul(n.saturating_sub(1)).ok_or_else(|| overflow("ordering_fraction"))?;
    let two_r = r.checked_mul(2).ok_or_else(|| overflow("ordering_fraction"))?;
    Rat::ratio(two_r, den)
}

/// Number of linear extensions (natural labellings), DP over down-closed subsets.
pub fn n_linext(p: &Order) -> KResult<u128> {
    let n = p.n();
    if n > SUBSET_CAP {
        return err(ErrorCode::Overflow, format!("n_linext: n = {n} exceeds the declared cap {SUBSET_CAP}"));
    }
    let pred: Vec<u64> = (0..n)
        .map(|v| {
            (0..n)
                .filter(|&u| lt(p, u, v))
                .fold(0u64, |m, u| m | 1u64.checked_shl(u32::try_from(u).unwrap_or(63)).unwrap_or(0))
        })
        .collect();
    let size = 1usize.checked_shl(u32::try_from(n).unwrap_or(0)).unwrap_or(0);
    let mut f = vec![0u128; size];
    if let Some(z) = f.get_mut(0) {
        *z = 1;
    }
    for mask in 0..size {
        let cur = f.get(mask).copied().unwrap_or(0);
        if cur == 0 {
            continue;
        }
        let m = u64::try_from(mask).unwrap_or(0);
        for (v, &pv) in pred.iter().enumerate() {
            let bit = 1u64.checked_shl(u32::try_from(v).unwrap_or(63)).unwrap_or(0);
            if m & bit == 0 && pv & m == pv {
                let next = usize::try_from(m | bit).unwrap_or(0);
                if let Some(slot) = f.get_mut(next) {
                    *slot = slot.checked_add(cur).ok_or_else(|| overflow("n_linext"))?;
                }
            }
        }
    }
    Ok(f.last().copied().unwrap_or(1))
}

/// Is `perm` an automorphism (`x ≤ y ⇔ π(x) ≤ π(y)`)? Not a permutation → `CertificateInvalid(Permutation)`.
pub fn is_aut(p: &Order, perm: &[usize]) -> KResult<bool> {
    let pm = crate::kernel::order::Perm::new(perm.to_vec())?;
    if pm.n() != p.n() {
        return err(ErrorCode::WidthMismatch, "automorphism of the wrong size");
    }
    for x in 0..p.n() {
        for y in 0..p.n() {
            if p.le(x, y)? != p.le(pm.apply(x)?, pm.apply(y)?)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn next_perm(v: &mut [usize]) -> bool {
    // Lexicographic successor (bounded: each call is O(n)).
    let n = v.len();
    let Some(i) = (1..n).rev().find(|&i| v.get(i.saturating_sub(1)) < v.get(i)) else { return false };
    let i = i.saturating_sub(1);
    let Some(j) = (i.saturating_add(1)..n).rev().find(|&j| v.get(j) > v.get(i)) else { return false };
    v.swap(i, j);
    if let Some(tail) = v.get_mut(i.saturating_add(1)..) {
        tail.reverse();
    }
    true
}

/// `|Aut(P)|` by enumeration of all `n!` permutations (`n ≤ PERM_CAP`).
pub fn aut_count(p: &Order) -> KResult<u128> {
    let n = p.n();
    if n > PERM_CAP {
        return err(ErrorCode::Overflow, format!("aut_count: n = {n} exceeds the declared cap {PERM_CAP}"));
    }
    let mut v: Vec<usize> = (0..n).collect();
    let mut c = 0u128;
    loop {
        if is_aut(p, &v)? {
            c = c.saturating_add(1);
        }
        if !next_perm(&mut v) {
            return Ok(c);
        }
    }
}

/// Exact-symmetry certificate in "full list" form: every listed permutation must
/// be an automorphism (`CertificateInvalid[aut]`), and the list must be the
/// whole group (`[aut-complete]`) — checked by enumeration, which also covers closure under
/// inverses (spec ruling). Returns `|Aut(P)|`.
pub fn aut_cert(p: &Order, perms: &[Vec<usize>]) -> KResult<u128> {
    let mut seen: Vec<&Vec<usize>> = Vec::new();
    for g in perms {
        if !is_aut(p, g)? {
            return cert_err(CertDetail::Aut, format!("declared symmetry {g:?} is not an automorphism"));
        }
        if !seen.contains(&g) {
            seen.push(g);
        }
    }
    let total = aut_count(p)?;
    if u128::try_from(seen.len()).unwrap_or(u128::MAX) != total {
        return cert_err(CertDetail::AutComplete, format!("automorphism list incomplete: {} of {total}", seen.len()));
    }
    Ok(total)
}

/// Check a claimed natural labelling (linear extension) `lab` (element at each position).
pub fn nat_label(p: &Order, lab: &[usize]) -> KResult<()> {
    let pm = crate::kernel::order::Perm::new(lab.to_vec())?;
    if pm.n() != p.n() {
        return err(ErrorCode::WidthMismatch, format!("nat_label length {} != order size {}", pm.n(), p.n()));
    }
    let mut pos = vec![0usize; pm.n()];
    for (i, &e) in pm.as_slice().iter().enumerate() {
        if let Some(slot) = pos.get_mut(e) {
            *slot = i;
        }
    }
    for (x, y) in pairs(p) {
        if pos.get(x) > pos.get(y) {
            return cert_err(CertDetail::Natural, format!("labelling puts {y} before {x} although {x} < {y}"));
        }
    }
    Ok(())
}

/// `∃` a linear extension, with the supplied witness sequence `seq` (element at
/// each position): a failing witness is `CertificateInvalid[witness]` (spec
/// §4.2: an existential claim's witness fails its predicate).
pub fn exists_linext(p: &Order, seq: &[usize]) -> KResult<()> {
    nat_label(p, seq).map_err(|e| match e.code {
        ErrorCode::CertificateInvalid(CertDetail::Natural) => {
            crate::kernel::error::KernelError::new(ErrorCode::CertificateInvalid(CertDetail::Witness), e.detail)
        }
        _ => e,
    })
}

fn check_partition(p: &Order, parts: &[Vec<usize>], chain: bool) -> KResult<usize> {
    let tag = if chain { CertDetail::ChainCover } else { CertDetail::AntichainPartition };
    let mut all: Vec<usize> = parts.iter().flatten().copied().collect();
    all.sort_unstable();
    if all != (0..p.n()).collect::<Vec<_>>() {
        return cert_err(tag, "not a partition of Fin[n]");
    }
    for part in parts {
        if part.is_empty() {
            return cert_err(tag, "partition contains an empty block");
        }
        for &a in part {
            for &b in part {
                if a == b {
                    continue;
                }
                let comparable = lt(p, a, b) || lt(p, b, a);
                if chain != comparable {
                    return cert_err(
                        tag,
                        format!("part {part:?} is not a{}", if chain { " chain" } else { "n antichain" }),
                    );
                }
            }
        }
    }
    Ok(parts.len())
}

/// Checked chain cover; returns its size (an upper bound witness for width).
pub fn chain_cover(p: &Order, chains: &[Vec<usize>]) -> KResult<usize> {
    check_partition(p, chains, true)
}

/// Checked antichain partition; returns its size (an upper bound witness for height).
pub fn antichain_partition(p: &Order, acs: &[Vec<usize>]) -> KResult<usize> {
    check_partition(p, acs, false)
}

/// All maximal antichains, each sorted, in lexicographic order (`n ≤ SUBSET_CAP`).
pub fn max_antichains(p: &Order) -> KResult<Vec<Vec<usize>>> {
    let n = p.n();
    if n > SUBSET_CAP {
        return err(ErrorCode::Overflow, format!("max_antichains: n = {n} exceeds the cap {SUBSET_CAP}"));
    }
    if n == 0 {
        return Ok(vec![vec![]]);
    }
    let incomparable = |a: usize, b: usize| !lt(p, a, b) && !lt(p, b, a);
    let size = 1usize.checked_shl(u32::try_from(n).unwrap_or(0)).unwrap_or(0);
    let mut out = Vec::new();
    for mask in 1..size {
        let s: Vec<usize> =
            (0..n).filter(|&i| mask.checked_shr(u32::try_from(i).unwrap_or(63)).unwrap_or(0) & 1 == 1).collect();
        let anti = s.iter().all(|&a| s.iter().all(|&b| a == b || incomparable(a, b)));
        if anti && (0..n).filter(|z| !s.contains(z)).all(|z| s.iter().any(|&a| !incomparable(a, z))) {
            out.push(s);
        }
    }
    out.sort();
    Ok(out)
}

/// Causal order of points with integer light-cone coordinates:
/// `x ≤ y ⇔ u_x ≤ u_y ∧ v_x ≤ v_y` (POCert-checked; coincident points violate antisymmetry).
pub fn lightcone(u: &[i128], v: &[i128]) -> KResult<Order> {
    if u.len() != v.len() {
        return err(ErrorCode::WidthMismatch, "lightcone coordinate lists differ in length");
    }
    let n = u.len();
    let mut r = Rel::empty(n);
    for (x, (ux, vx)) in u.iter().zip(v).enumerate() {
        for (y, (uy, vy)) in u.iter().zip(v).enumerate() {
            if ux <= uy && vx <= vy {
                r.insert(x, y)?;
            }
        }
    }
    Order::order(r)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn order(n: usize, pairs: &[(usize, usize)]) -> Order {
        let mut r = Rel::identity(n);
        for &(a, b) in pairs {
            r.insert(a, b).unwrap();
        }
        Order::order(r.closure()).unwrap()
    }

    #[test]
    fn diamond_structure() {
        let diamond = order(4, &[(0, 1), (0, 2), (1, 3), (2, 3)]);
        assert_eq!(links(&diamond).unwrap().len(), 4);
        assert_eq!(pairs(&diamond).len(), 5);
        assert_eq!((width(&diamond), diamond.height().unwrap().value()), (2, 3));
        assert_eq!(n_linext(&diamond).unwrap(), 2);
        assert_eq!(aut_count(&diamond).unwrap(), 2);
        assert_eq!(nint(&diamond, 0).unwrap(), 4);
        assert_eq!(nint(&diamond, 2).unwrap(), 1);
        assert_eq!(ordering_fraction(&diamond).unwrap(), Rat::ratio(5, 6).unwrap());
        assert_eq!(max_antichains(&diamond).unwrap(), vec![vec![0], vec![1, 2], vec![3]]);
    }

    #[test]
    fn diamond_aut_certificates() {
        let diamond = order(4, &[(0, 1), (0, 2), (1, 3), (2, 3)]);
        assert_eq!(aut_cert(&diamond, &[vec![0, 1, 2, 3], vec![0, 2, 1, 3]]).unwrap(), 2);
        let e = aut_cert(&diamond, &[vec![0, 1, 2, 3], vec![3, 1, 2, 0]]).unwrap_err();
        assert_eq!(e.code, ErrorCode::CertificateInvalid(CertDetail::Aut));
        assert_eq!(
            aut_cert(&diamond, &[vec![0, 1, 2, 3]]).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::AutComplete)
        );
    }

    #[test]
    fn x_order_certificates() {
        let x_order = order(6, &[(0, 2), (1, 2), (1, 3), (2, 4), (3, 4), (3, 5)]);
        assert_eq!(
            nat_label(&x_order, &[2, 0, 1, 3, 4, 5]).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::Natural)
        );
        nat_label(&x_order, &[0, 1, 2, 3, 4, 5]).unwrap();
        exists_linext(&x_order, &[1, 3, 0, 2, 5, 4]).unwrap();
        assert_eq!(
            exists_linext(&x_order, &[2, 0, 1, 3, 4, 5]).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::Witness)
        );
        assert_eq!(chain_cover(&x_order, &[vec![0, 2, 4], vec![1, 3, 5]]).unwrap(), 2);
        assert_eq!(
            chain_cover(&x_order, &[vec![0, 1], vec![2, 3, 4, 5]]).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::ChainCover)
        );
        assert_eq!(antichain_partition(&x_order, &[vec![0, 1], vec![2, 3], vec![4, 5]]).unwrap(), 3);
        assert_eq!(
            antichain_partition(&x_order, &[vec![0, 2], vec![1, 3, 4, 5]]).unwrap_err().code,
            ErrorCode::CertificateInvalid(CertDetail::AntichainPartition)
        );
    }

    #[test]
    fn x_order_structure() {
        let x_order = order(6, &[(0, 2), (1, 2), (1, 3), (2, 4), (3, 4), (3, 5)]);
        assert_eq!(width(&x_order), 2);
        assert_eq!(minimal(&x_order), vec![0, 1]);
        assert_eq!(maximal(&x_order), vec![4, 5]);
        assert!(reverse(&x_order).unwrap().le(4, 0).unwrap());
    }

    #[test]
    fn chain_and_antichain_width() {
        let chain = order(5, &[(0, 1), (1, 2), (2, 3), (3, 4)]);
        assert_eq!(width(&chain), 1);
        assert_eq!(bd_action(&chain).unwrap(), 5 - 8 + 12 - 4);
        let anti = Order::order(Rel::identity(4)).unwrap();
        assert_eq!(width(&anti), 4);
    }

    #[test]
    fn nat_label_rejects_empty_and_partial_permutations() {
        let r = Rel::from_matrix(&[vec![true, true, true], vec![false, true, true], vec![false, false, true]]).unwrap();
        let o = Order::order(r).unwrap();
        assert_eq!(nat_label(&o, &[]).unwrap_err().code, ErrorCode::WidthMismatch);
        assert_eq!(exists_linext(&o, &[]).unwrap_err().code, ErrorCode::WidthMismatch);
        assert_eq!(nat_label(&o, &[0, 1]).unwrap_err().code, ErrorCode::WidthMismatch);
        assert!(nat_label(&o, &[0, 1, 2]).is_ok());
    }
}
