//! Kinded measures on integer points (spec §3.2). Different lengths are
//! different types: `axis`, `path`, `Q_b`, `Q_r`, `Q_g` carry distinct
//! [`Kind`]s, so e.g. `Q_b + path` is `KindMismatch` (kind is checked before grain, even though
//! quadrances have grain `u²`). No root extraction exists, so nothing turns a
//! quadrance into a length.
//!
//! Widths come straight from the scalar rules: for `Pt[2, Z[w]@u]`,
//! `dx : Z[w+1]`, `dx² : Z[2w+2]`, `dx² ± dy² : Z[2w+3]` — matching the spec's
//! `Len<quad_*>[2w+3]@u²`.

use super::error::{err, ErrorCode, KResult};
use super::finset::{size_err, wide};
use super::grain::{Grain, Kind};
use super::scalar::{clog2, Z};

/// A point `Pt[n, Z[w]@u]` is a slice of coordinates.
pub type Pt = [Z];

fn coord(p: &Pt, i: usize) -> KResult<&Z> {
    match p.get(i) {
        Some(z) => Ok(z),
        None => super::finset::index_err(i, p.len()),
    }
}

/// Every coordinate of a point must be unkinded (`Kind::None`) and share one
/// uniform grain `u` (spec §3.2: `Pt[n, Z[w]@u]`). Kind is checked before grain.
fn check_coord(z: &Z, expected_grain: &Grain) -> KResult<()> {
    if z.kind() != Kind::None {
        return err(
            ErrorCode::KindMismatch,
            format!("point coordinate must be unkinded, got {:?}", z.kind()),
        );
    }
    if z.grain() != expected_grain {
        return err(
            ErrorCode::GrainMismatch,
            format!("mixed coordinate grains {} and {}", expected_grain, z.grain()),
        );
    }
    Ok(())
}

/// `axis_i(A, B) : Len<axis>[w+1]@u` — signed step count along axis `i`.
pub fn axis(i: usize, a: &Pt, b: &Pt) -> KResult<Z> {
    let ca = coord(a, i)?;
    let cb = coord(b, i)?;
    check_coord(ca, ca.grain())?;
    check_coord(cb, ca.grain())?;
    Ok(cb.sub(ca)?.with_kind(Kind::Axis))
}

/// `path(A, B) : Len<path>[w+1+clog2 n]@u` — taxicab count `Σ|dᵢ|`.
pub fn path(a: &Pt, b: &Pt) -> KResult<Z> {
    if a.len() != b.len() {
        return size_err(a.len(), b.len());
    }
    let first = coord(a, 0)?;
    let u = first.grain();
    let mut w = 0u32;
    let mut total: i128 = 0;
    for (x, y) in a.iter().zip(b) {
        check_coord(x, u)?;
        check_coord(y, u)?;
        let d = y.sub(x)?;
        w = w.max(d.width());
        total = total
            .checked_add(d.value().checked_abs().unwrap_or(i128::MAX))
            .ok_or_else(|| super::error::overflow("path"))?;
    }
    let w = w.saturating_add(clog2(wide(a.len())));
    if w > super::scalar::MAX_WIDTH {
        return Err(super::error::overflow("path width exceeds MAX_WIDTH"));
    }
    // Σ of n terms each < 2^(w_d − 1) fits Z[w_d + clog2 n].
    Ok(Z::new(total, w, u.clone())?.with_kind(Kind::Path))
}

fn d2(a: &Pt, b: &Pt) -> KResult<(Z, Z)> {
    if a.len() != 2 || b.len() != 2 {
        return err(ErrorCode::WidthMismatch, "quadrances need Pt[2, …]");
    }
    let a0 = coord(a, 0)?;
    let a1 = coord(a, 1)?;
    let b0 = coord(b, 0)?;
    let b1 = coord(b, 1)?;
    let u = a0.grain();
    check_coord(a0, u)?;
    check_coord(a1, u)?;
    check_coord(b0, u)?;
    check_coord(b1, u)?;
    Ok((b0.sub(a0)?, b1.sub(a1)?))
}

/// `Q_b(A, B) = dx² + dy² : Len<quad_b>[2w+3]@u²`.
#[allow(non_snake_case)]
pub fn Q_b(a: &Pt, b: &Pt) -> KResult<Z> {
    let (dx, dy) = d2(a, b)?;
    Ok(dx.mul(&dx)?.add(&dy.mul(&dy)?)?.with_kind(Kind::QuadB))
}

/// `Q_r(A, B) = dx² − dy² : Len<quad_r>[2w+3]@u²`.
#[allow(non_snake_case)]
pub fn Q_r(a: &Pt, b: &Pt) -> KResult<Z> {
    let (dx, dy) = d2(a, b)?;
    Ok(dx.mul(&dx)?.sub(&dy.mul(&dy)?)?.with_kind(Kind::QuadR))
}

/// `Q_g(A, B) = 2·dx·dy : Len<quad_g>[2w+3]@u²` (computed as `dx·dy + dx·dy`).
#[allow(non_snake_case)]
pub fn Q_g(a: &Pt, b: &Pt) -> KResult<Z> {
    let (dx, dy) = d2(a, b)?;
    let m = dx.mul(&dy)?;
    Ok(m.add(&m)?.with_kind(Kind::QuadG))
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use crate::kernel::grain::Grain;

    fn pt(x: i128, y: i128) -> Vec<Z> {
        let px = Grain::unit("px");
        vec![Z::new(x, 8, px.clone()).unwrap(), Z::new(y, 8, px).unwrap()]
    }

    /// Spec example 2 (suite RT-02 values).
    #[test]
    fn pythagoras_with_kinds() {
        let (r1, r2, r3) = (pt(3, 0), pt(0, 4), pt(0, 0));
        let k1 = Q_b(&r2, &r3).unwrap();
        let k2 = Q_b(&r1, &r3).unwrap();
        let k3 = Q_b(&r1, &r2).unwrap();
        assert_eq!((k1.value(), k1.width(), k1.kind()), (16, 19, Kind::QuadB));
        assert_eq!(k1.grain().to_string(), "px^2");
        assert_eq!((k2.value(), k3.value()), (9, 25));
        assert!(k1.add(&k2).unwrap().eq_value(&k3).unwrap());
        let p = path(&r1, &r2).unwrap();
        assert_eq!((p.value(), p.width(), p.kind()), (7, 10, Kind::Path));
        let e = k3.add(&p).unwrap_err();
        // Spec Example 2 / suite RJ-37: `K3 + P` is KindMismatch (kind checked before grain).
        assert_eq!(e.code, ErrorCode::KindMismatch);
        assert_eq!(axis(1, &r1, &r2).unwrap().value(), 4);
    }

    /// Suite CH-01 and the chromogeometry identity Q_b² = Q_r² + Q_g².
    #[test]
    fn chromogeometry_identity() {
        let (o, v) = (pt(0, 0), pt(3, 4));
        let (b, r, g) = (Q_b(&o, &v).unwrap(), Q_r(&o, &v).unwrap(), Q_g(&o, &v).unwrap());
        assert_eq!((b.value(), r.value(), g.value()), (25, -7, 24));
        assert_eq!(b.add(&r).unwrap_err().code, ErrorCode::KindMismatch);
        // Products drop the kind, so the identity is well-typed.
        let lhs = b.mul(&b).unwrap();
        let rhs = r.mul(&r).unwrap().add(&g.mul(&g).unwrap()).unwrap();
        assert!(lhs.eq_value(&rhs).unwrap());
        for (x1, y1, x2, y2) in [(-127, 127, 127, -127), (5, -9, -3, 100), (0, 0, 0, 0)] {
            let (a, c) = (pt(x1, y1), pt(x2, y2));
            let (b, r, g) = (Q_b(&a, &c).unwrap(), Q_r(&a, &c).unwrap(), Q_g(&a, &c).unwrap());
            let rhs = r.mul(&r).unwrap().add(&g.mul(&g).unwrap()).unwrap();
            assert!(b.mul(&b).unwrap().eq_value(&rhs).unwrap());
        }
    }

    /// Regression: mixed coordinate grains and pre-kinded coordinates are rejected.
    #[test]
    fn rejects_mixed_coordinate_grains_and_prekinded_coords() {
        let px = Grain::unit("px");
        let tick = Grain::unit("tick");
        let a = vec![Z::new(0, 8, px.clone()).unwrap(), Z::new(0, 8, tick.clone()).unwrap()];
        let b = vec![Z::new(1, 8, px.clone()).unwrap(), Z::new(1, 8, tick).unwrap()];
        assert_eq!(path(&a, &b).unwrap_err().code, ErrorCode::GrainMismatch);
        assert_eq!(Q_g(&a, &b).unwrap_err().code, ErrorCode::GrainMismatch);
        assert_eq!(Q_b(&a, &b).unwrap_err().code, ErrorCode::GrainMismatch);
        assert_eq!(Q_r(&a, &b).unwrap_err().code, ErrorCode::GrainMismatch);

        let ka = vec![Z::new(0, 8, px.clone()).unwrap().with_kind(Kind::Axis), Z::new(0, 8, px.clone()).unwrap()];
        let kb = vec![Z::new(1, 8, px.clone()).unwrap().with_kind(Kind::Axis), Z::new(1, 8, px).unwrap()];
        assert_eq!(axis(0, &ka, &kb).unwrap_err().code, ErrorCode::KindMismatch);
        assert_eq!(path(&ka, &kb).unwrap_err().code, ErrorCode::KindMismatch);
        assert_eq!(Q_g(&ka, &kb).unwrap_err().code, ErrorCode::KindMismatch);
        assert_eq!(Q_b(&ka, &kb).unwrap_err().code, ErrorCode::KindMismatch);
        assert_eq!(Q_r(&ka, &kb).unwrap_err().code, ErrorCode::KindMismatch);
    }
}
