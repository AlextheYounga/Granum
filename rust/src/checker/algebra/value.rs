use crate::kernel::error::KResult;
use crate::{ErrorCode, FormatError, KernelError, NonZero};

use super::domains::Dom;

#[derive(Debug, Clone)]
pub(super) enum V<F> {
    S(F),
    L(Vec<V<F>>),
}

/// Outcome of a check: Ok, a kernel error (comparable with expect_error), a
/// genuine mismatch, or "unsupported" (skip).
#[derive(Debug)]
pub enum Fail {
    Kernel(KernelError),
    Mismatch(String),
    Unsupported(String),
    /// A suite-format error (a separate class from the kernel codes).
    Format(FormatError),
}

impl From<KernelError> for Fail {
    fn from(e: KernelError) -> Fail {
        Fail::Kernel(e)
    }
}

pub type R<T> = Result<T, Fail>;

pub(super) fn mismatch<T>(s: String) -> R<T> {
    Err(Fail::Mismatch(s))
}

pub(super) fn scalar<F: Dom>(v: &V<F>) -> R<F> {
    match v {
        V::S(x) => Ok(x.clone()),
        V::L(_) => mismatch("expected a scalar".into()),
    }
}

pub(super) fn flat<F: Dom>(v: &V<F>) -> R<Vec<F>> {
    match v {
        V::L(xs) => xs.iter().map(scalar).collect(),
        V::S(_) => mismatch("expected a vector".into()),
    }
}

pub(super) fn matrix<F: Dom>(v: &V<F>) -> R<Vec<Vec<F>>> {
    match v {
        V::L(rows) => rows.iter().map(flat).collect(),
        V::S(_) => mismatch("expected a matrix".into()),
    }
}

pub(super) fn vecv<F>(xs: Vec<F>) -> V<F> {
    V::L(xs.into_iter().map(V::S).collect())
}

pub(super) fn nat_arg<F: Dom>(v: &V<F>) -> R<usize> {
    let x = scalar(v)?;
    x.to_int().and_then(|n| usize::try_from(n).ok()).ok_or_else(|| Fail::Mismatch("expected a natural".into()))
}

pub(super) fn div<F: Dom>(a: &F, b: &F) -> R<F> {
    match NonZero::new(b.clone()) {
        Some(nz) => Ok(a.div(&nz)?),
        None => Err(KernelError::new(ErrorCode::DivisionByZero, format!("{a} / 0")).into()),
    }
}

pub(super) fn pow<F: Dom>(c: &F::Ctx, a: &F, mut n: usize) -> R<F> {
    let mut base = a.clone();
    let mut r = F::from_int(c, 1)?;
    while n > 0 {
        if n & 1 == 1 {
            r = r.mul(&base)?;
        }
        n >>= 1;
        if n > 0 {
            base = base.mul(&base)?;
        }
    }
    Ok(r)
}

pub(super) fn vec_bin<F: Dom>(op: char, a: &V<F>, b: &V<F>) -> R<V<F>> {
    match (op, a, b) {
        ('+', V::L(_), V::L(_)) => {
            let (x, y) = (flat(a)?, flat(b)?);
            if x.len() != y.len() {
                return Err(KernelError::new(
                    ErrorCode::WidthMismatch,
                    format!("vector length mismatch: {} vs {}", x.len(), y.len()),
                )
                .into());
            }
            Ok(vecv(x.iter().zip(&y).map(|(p, q)| p.add(q)).collect::<KResult<_>>()?))
        }
        ('-', V::L(_), V::L(_)) => {
            let (x, y) = (flat(a)?, flat(b)?);
            if x.len() != y.len() {
                return Err(KernelError::new(
                    ErrorCode::WidthMismatch,
                    format!("vector length mismatch: {} vs {}", x.len(), y.len()),
                )
                .into());
            }
            Ok(vecv(x.iter().zip(&y).map(|(p, q)| p.sub(q)).collect::<KResult<_>>()?))
        }
        ('*', V::S(s), V::L(_)) | ('*', V::L(_), V::S(s)) => {
            let v = if let V::L(_) = a { flat(a)? } else { flat(b)? };
            Ok(vecv(v.iter().map(|y| s.mul(y)).collect::<KResult<_>>()?))
        }
        _ => Err(Fail::Unsupported(format!("vector op {op}"))),
    }
}

pub(super) fn strip_v<F: Dom>(v: &[V<F>]) -> &[V<F>] {
    let mut n = v.len();
    while n > 0 && matches!(&v[n - 1], V::S(x) if x.is_zero()) {
        n -= 1;
    }
    &v[..n]
}

pub(super) fn same<F: Dom>(a: &V<F>, b: &V<F>) -> bool {
    match (a, b) {
        (V::S(x), V::S(y)) => x.eq_exact(y),
        (V::L(x), V::L(y)) => {
            let flat = |v: &[V<F>]| v.iter().all(|e| matches!(e, V::S(_)));
            let (x, y) = if flat(x) && flat(y) { (strip_v(x), strip_v(y)) } else { (&x[..], &y[..]) };
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| same(p, q))
        }
        _ => false,
    }
}

pub(super) fn show<F: Dom>(v: &V<F>) -> String {
    match v {
        V::S(x) => x.to_string(),
        V::L(xs) => format!("[{}]", xs.iter().map(show).collect::<Vec<_>>().join(", ")),
    }
}
