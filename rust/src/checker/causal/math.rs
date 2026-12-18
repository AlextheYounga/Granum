use crate::library::{orders, poly as upoly};
use crate::{ErrorCode, KernelError, Order, Rat};

use super::values::{kerr, m, Fail, R};

pub(super) fn fact(n: usize) -> R<Rat> {
    if n > 200 {
        return kerr(ErrorCode::Overflow, format!("fact({n}) exceeds cap 200"));
    }
    let mut r = Rat::ONE;
    for k in 2..=n {
        r = r.mul(Rat::from_int(k as i128))?;
    }
    Ok(r)
}

pub(super) fn binom(n: usize, k: usize) -> R<Rat> {
    if k > n {
        return Ok(Rat::ZERO);
    }
    Ok(Rat::from_int(i128::try_from(upoly::binom(n as u64, k as u64)?).map_err(|_| Fail::M("binom".into()))?))
}

pub(super) fn rpow(x: Rat, e: i128) -> R<Rat> {
    let mut base = x;
    let mut exp = e.unsigned_abs();
    let mut r = Rat::ONE;
    while exp > 0 {
        if exp & 1 == 1 {
            r = r.mul(base)?;
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul(base)?;
        }
    }
    if e < 0 {
        let nz = r.nz().ok_or_else(|| Fail::K(KernelError::new(ErrorCode::DivisionByZero, "0^-k")))?;
        r = Rat::recip(&nz)?;
    }
    Ok(r)
}

pub(super) fn div_rat(a: Rat, b: Rat) -> R<Rat> {
    let nz = b.nz().ok_or_else(|| Fail::K(KernelError::new(ErrorCode::DivisionByZero, format!("{a} / 0"))))?;
    Ok(a.div(&nz)?)
}

/// Γ(a/2)/Γ(b/2) for a, b ≥ 1 of the same parity (a finite product).
pub(super) fn gamma_ratio(a: i128, b: i128) -> R<Rat> {
    if a < 1 || b < 1 || (a - b) % 2 != 0 {
        return m("gamma_ratio needs positive arguments of equal parity");
    }
    let (lo, hi, inv) = if a <= b { (a, b, true) } else { (b, a, false) };
    let mut p = Rat::ONE;
    let mut x = lo;
    while x < hi {
        p = p.mul(Rat::ratio(x, 2)?)?; // Γ(x/2 + 1) = (x/2) Γ(x/2)
        x += 2;
    }
    if inv {
        div_rat(Rat::ONE, p)
    } else {
        Ok(p)
    }
}

/// Myrheim–Meyer f(d) = d! / (2 ∏_{k=0}^{d−1} (d/2 + k)).
pub(super) fn mm_f(d: usize) -> R<Rat> {
    let mut p = Rat::ONE;
    for k in 0..d {
        p = p.mul(Rat::ratio(d as i128 + 2 * k as i128, 2)?)?;
    }
    div_rat(fact(d)?, Rat::from_int(2).mul(p)?)
}

pub(super) fn lightcone(u: &[i128], v: &[i128]) -> R<Order> {
    Ok(orders::lightcone(u, v)?)
}

pub(super) fn ranks(u: &[i128]) -> Vec<usize> {
    u.iter().map(|x| u.iter().filter(|y| *y < x).count()).collect()
}

// ----------------------------------------------------------------------------- evaluator
