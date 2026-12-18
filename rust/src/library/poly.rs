//! Polynumbers and truncated series (library; generic over [`ExactField`]).
//! A polynumber is a coefficient vector, lowest degree first, trailing zeros
//! stripped (so `[]` is 0). Names follow the shared suite.

use crate::kernel::error::{err, overflow, ErrorCode, KResult};
use crate::kernel::scalar::{IsZero, NonZero};

use super::field::ExactField;

/// Strip trailing zeros.
pub fn strip<F: ExactField>(mut p: Vec<F>) -> Vec<F> {
    while p.last().is_some_and(IsZero::is_zero) {
        p.pop();
    }
    p
}

/// `padd(p, q)`.
pub fn padd<F: ExactField>(ctx: &F::Ctx, p: &[F], q: &[F]) -> KResult<Vec<F>> {
    let z = F::from_int(ctx, 0)?;
    let n = p.len().max(q.len());
    let out = (0..n).map(|i| p.get(i).unwrap_or(&z).add(q.get(i).unwrap_or(&z))).collect::<KResult<Vec<F>>>()?;
    Ok(strip(out))
}

/// `pmul(p, q)`.
pub fn pmul<F: ExactField>(ctx: &F::Ctx, p: &[F], q: &[F]) -> KResult<Vec<F>> {
    if p.is_empty() || q.is_empty() {
        return Ok(Vec::new());
    }
    let len = p.len().saturating_add(q.len()).saturating_sub(1);
    let mut r = vec![F::from_int(ctx, 0)?; len];
    for (i, a) in p.iter().enumerate() {
        for (j, b) in q.iter().enumerate() {
            let k = i.saturating_add(j); // < len
            if let Some(slot) = r.get_mut(k) {
                *slot = slot.add(&a.mul(b)?)?;
            }
        }
    }
    Ok(strip(r))
}

/// `pscale(c, p)`.
pub fn pscale<F: ExactField>(c: &F, p: &[F]) -> KResult<Vec<F>> {
    Ok(strip(p.iter().map(|a| c.mul(a)).collect::<KResult<Vec<F>>>()?))
}

/// `peval(p, x)` by Horner.
pub fn peval<F: ExactField>(ctx: &F::Ctx, p: &[F], x: &F) -> KResult<F> {
    let mut acc = F::from_int(ctx, 0)?;
    for a in p.iter().rev() {
        acc = acc.mul(x)?.add(a)?;
    }
    Ok(acc)
}

/// `pcomp(p, q) = p(q)` by Horner.
pub fn pcomp<F: ExactField>(ctx: &F::Ctx, p: &[F], q: &[F]) -> KResult<Vec<F>> {
    let mut acc: Vec<F> = Vec::new();
    for a in p.iter().rev() {
        acc = padd(ctx, &pmul(ctx, &acc, q)?, std::slice::from_ref(a))?;
    }
    Ok(acc)
}

/// `binom(n, k)` exactly (checked).
pub fn binom(n: u64, k: u64) -> KResult<u128> {
    if k > n {
        return Ok(0);
    }
    let k = k.min(n.saturating_sub(k));
    let mut r: u128 = 1;
    for i in 0..k {
        // r · (n − i) / (i + 1) stays an integer at each step.
        r = r
            .checked_mul(u128::from(n.saturating_sub(i)))
            .and_then(|x| x.checked_div(u128::from(i.saturating_add(1))))
            .ok_or_else(|| overflow("binom"))?;
    }
    Ok(r)
}

/// `psubd(p, k)`: coefficient of `β^k` in `p(α+β)` (the k-th subderivative).
pub fn psubd<F: ExactField>(ctx: &F::Ctx, p: &[F], k: usize) -> KResult<Vec<F>> {
    let mut out = Vec::new();
    for (n, a) in p.iter().enumerate().skip(k) {
        let b =
            binom(u64::try_from(n).map_err(|_| overflow("psubd"))?, u64::try_from(k).map_err(|_| overflow("psubd"))?)?;
        let b = F::from_int(ctx, i128::try_from(b).map_err(|_| overflow("psubd"))?)?;
        out.push(b.mul(a)?);
    }
    Ok(strip(out))
}

/// `pderiv(p) = psubd(p, 1)`.
pub fn pderiv<F: ExactField>(ctx: &F::Ctx, p: &[F]) -> KResult<Vec<F>> {
    psubd(ctx, p, 1)
}

/// `ptaylor(p) = [psubd(p, k) for k in 0..len(p)]`.
pub fn ptaylor<F: ExactField>(ctx: &F::Ctx, p: &[F]) -> KResult<Vec<Vec<F>>> {
    (0..p.len()).map(|k| psubd(ctx, p, k)).collect()
}

/// `strunc(p, N)`: drop degrees `≥ N`.
pub fn strunc<F: ExactField>(p: &[F], n: usize) -> Vec<F> {
    strip(p.iter().take(n).cloned().collect())
}

/// `scomp(p, q, N)`: composition truncated below degree `N`; `q₀ ≠ 0` is `NotGrounded`.
pub fn scomp<F: ExactField>(ctx: &F::Ctx, p: &[F], q: &[F], n: usize) -> KResult<Vec<F>> {
    if q.first().is_some_and(|c| !c.is_zero()) {
        return err(ErrorCode::NotGrounded, "inner series has a constant term");
    }
    let mut acc: Vec<F> = Vec::new();
    for a in p.iter().rev() {
        acc = strunc(&padd(ctx, &pmul(ctx, &acc, q)?, std::slice::from_ref(a))?, n);
    }
    Ok(acc)
}

/// `sinv(p, N)`: compositional inverse below degree `N`; needs `p₀ = 0`, `NZ(p₁)`,
/// else `NoCompositionalInverse`.
pub fn sinv<F: ExactField>(ctx: &F::Ctx, series: &[F], degree: usize) -> KResult<Vec<F>> {
    let bad = || err(ErrorCode::NoCompositionalInverse, "need c0 = 0 and c1 ≠ 0");
    if series.first().is_some_and(|c| !c.is_zero()) {
        return bad();
    }
    let Some(p1) = series.get(1).cloned().and_then(NonZero::new) else { return bad() };
    if degree <= 1 {
        return Ok(Vec::new());
    }
    let one = F::from_int(ctx, 1)?;
    let mut inverse = vec![F::from_int(ctx, 0)?, one.div(&p1)?];
    for index in 2..degree {
        let mut trial = inverse.clone();
        trial.push(F::from_int(ctx, 0)?);
        let composed = scomp(ctx, series, &trial, index.saturating_add(1))?;
        let coefficient = match composed.get(index) {
            Some(value) => value.clone(),
            None => F::from_int(ctx, 0)?,
        };
        if let Some(slot) = trial.get_mut(index) {
            *slot = coefficient.div(&p1)?.neg()?;
        }
        inverse = trial;
    }
    Ok(strip(inverse))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::library::rat::Rat;

    fn v(xs: &[i128]) -> Vec<Rat> {
        xs.iter().map(|&x| Rat::from_int(x)).collect()
    }

    #[test]
    fn suite_ac01_ac02_ac04() {
        let (p, q) = (v(&[1, -1, 3, 2]), v(&[4, -2, 1, -5]));
        assert_eq!(pmul(&(), &p, &q).unwrap(), v(&[4, -6, 15, -4, 4, -13, -10]));
        let p = v(&[1, 3, 4]);
        assert_eq!(pcomp(&(), &p, &v(&[2, 1])).unwrap(), v(&[23, 19, 4]));
        assert_eq!(peval(&(), &p, &Rat::from_int(2)).unwrap(), Rat::from_int(23));
        let q = v(&[-4, 7, 10, -6, 2]);
        assert_eq!(pderiv(&(), &q).unwrap(), v(&[7, 20, -18, 8]));
        assert_eq!(psubd(&(), &q, 2).unwrap(), v(&[10, -18, 12]));
        assert_eq!(ptaylor(&(), &q).unwrap().len(), 5);
        assert_eq!(binom(10, 3).unwrap(), 120);
    }

    #[test]
    fn series_inverse_and_errors() {
        let r = |n, d| Rat::ratio(n, d).unwrap();
        let e = vec![Rat::ZERO, Rat::ONE, r(1, 2), r(1, 6), r(1, 24), r(1, 120), r(1, 720)];
        let l = vec![Rat::ZERO, Rat::ONE, r(-1, 2), r(1, 3), r(-1, 4), r(1, 5), r(-1, 6)];
        assert_eq!(sinv(&(), &e, 7).unwrap(), l);
        assert_eq!(scomp(&(), &l, &e, 7).unwrap(), v(&[0, 1]));
        assert_eq!(scomp(&(), &e, &v(&[1, 1]), 7).unwrap_err().code, ErrorCode::NotGrounded);
        assert_eq!(sinv(&(), &v(&[0, 0, 1]), 5).unwrap_err().code, ErrorCode::NoCompositionalInverse);
    }
}
