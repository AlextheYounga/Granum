use std::collections::BTreeMap;
use std::fmt;

use crate::kernel::error::{err, ErrorCode, KResult, KernelError};
use crate::library::field::ExactField;

use super::nonzero::nz;

/// A monomial: exponent of variable `i` at index `i`, trailing zeros trimmed.
pub type Mono = Vec<u32>;

fn mono_mul(a: &Mono, b: &Mono) -> KResult<Mono> {
    let n = a.len().max(b.len());
    let mut m = Vec::with_capacity(n);
    for i in 0..n {
        let x = a.get(i).copied().unwrap_or(0);
        let y = b.get(i).copied().unwrap_or(0);
        m.push(x.checked_add(y).ok_or_else(|| KernelError::new(ErrorCode::Overflow, "monomial degree"))?);
    }
    Ok(m)
}

/// `a / b` if `b` divides `a`.
fn mono_div(a: &Mono, b: &Mono) -> Option<Mono> {
    if b.len() > a.len() {
        return None;
    }
    let mut m: Mono = Vec::with_capacity(a.len());
    for (i, &x) in a.iter().enumerate() {
        m.push(x.checked_sub(b.get(i).copied().unwrap_or(0))?);
    }
    while m.last() == Some(&0) {
        m.pop();
    }
    Some(m)
}

/// A sparse polynomial: nonzero coefficients only.
#[derive(Clone)]
pub struct Poly<F: ExactField> {
    pub(super) ctx: F::Ctx,
    terms: BTreeMap<Mono, F>,
}

impl<F: ExactField> Poly<F> {
    /// The zero polynomial.
    pub fn zero(ctx: &F::Ctx) -> Self {
        Poly { ctx: ctx.clone(), terms: BTreeMap::new() }
    }

    /// A constant.
    pub fn constant(c: F) -> Self {
        let mut p = Poly::zero(&c.ctx());
        if !c.is_zero() {
            p.terms.insert(Vec::new(), c);
        }
        p
    }

    /// The variable `x_i`.
    pub fn var(ctx: &F::Ctx, i: usize) -> KResult<Self> {
        let mut m = vec![0u32; i];
        m.push(1);
        let mut p = Poly::zero(ctx);
        p.terms.insert(m, F::from_int(ctx, 1)?);
        Ok(p)
    }

    /// Is this the zero polynomial?
    pub fn is_zero_poly(&self) -> bool {
        self.terms.is_empty()
    }

    /// The constant value, if the polynomial is constant.
    pub fn as_constant(&self) -> Option<F> {
        match self.terms.len() {
            0 => F::from_int(&self.ctx, 0).ok(),
            1 => self.terms.get(&Vec::new()).cloned(),
            _ => None,
        }
    }

    /// Terms (monomial, coefficient), in increasing monomial order.
    pub fn terms(&self) -> impl Iterator<Item = (&Mono, &F)> {
        self.terms.iter()
    }

    fn add_term(&mut self, m: Mono, c: F) -> KResult<()> {
        let v = match self.terms.remove(&m) {
            Some(old) => old.add(&c)?,
            None => c,
        };
        if !v.is_zero() {
            self.terms.insert(m, v);
        }
        Ok(())
    }

    fn same_ctx(&self, o: &Self) -> KResult<()> {
        if self.ctx != o.ctx {
            return err(ErrorCode::WidthMismatch, "polynomials over different fields");
        }
        Ok(())
    }

    /// `a + b`.
    pub fn add(&self, o: &Self) -> KResult<Self> {
        self.same_ctx(o)?;
        let mut r = self.clone();
        for (m, c) in &o.terms {
            r.add_term(m.clone(), c.clone())?;
        }
        Ok(r)
    }

    /// `−a`.
    pub fn neg(&self) -> KResult<Self> {
        let mut r = Poly::zero(&self.ctx);
        for (m, c) in &self.terms {
            r.terms.insert(m.clone(), c.neg()?);
        }
        Ok(r)
    }

    /// `a − b`.
    pub fn sub(&self, o: &Self) -> KResult<Self> {
        self.same_ctx(o)?;
        self.add(&o.neg()?)
    }

    /// `a × b`.
    pub fn mul(&self, o: &Self) -> KResult<Self> {
        self.same_ctx(o)?;
        let mut r = Poly::zero(&self.ctx);
        for (m1, c1) in &self.terms {
            for (m2, c2) in &o.terms {
                r.add_term(mono_mul(m1, m2)?, c1.mul(c2)?)?;
            }
        }
        Ok(r)
    }

    /// Multiply by a scalar.
    pub fn scale(&self, c: &F) -> KResult<Self> {
        self.mul(&Poly::constant(c.clone()))
    }

    /// Exact quotient `self / d` if `d` divides `self` (lex leading-term division),
    /// `None` otherwise. `d` must be nonzero (else `None`).
    pub fn exact_div(&self, d: &Self) -> KResult<Option<Self>> {
        self.same_ctx(d)?;
        let Some((dm, dc)) = d.terms.iter().next_back() else { return Ok(None) };
        let dc_nz = nz(dc.clone())?;
        let mut rem = self.clone();
        let mut q = Poly::zero(&self.ctx);
        while let Some((rm, rc)) = rem.terms.iter().next_back() {
            let Some(m) = mono_div(rm, dm) else { return Ok(None) };
            let c = rc.div(&dc_nz)?;
            let mut t = Poly::zero(&self.ctx);
            t.terms.insert(m.clone(), c.clone());
            rem = rem.sub(&t.mul(d)?)?;
            q.add_term(m, c)?;
        }
        Ok(Some(q))
    }

    /// Exact equality.
    pub fn eq_poly(&self, o: &Self) -> KResult<bool> {
        Ok(self.sub(o)?.is_zero_poly())
    }

    /// Keep only monomials whose weighted degree `Σ w_i e_i` is `< below`.
    pub fn truncate_weighted(&self, weights: &[(usize, u32)], below: u64) -> Self {
        let mut r = Poly::zero(&self.ctx);
        for (m, c) in &self.terms {
            let deg: u64 = weights
                .iter()
                .map(|&(i, w)| u64::from(m.get(i).copied().unwrap_or(0)).saturating_mul(u64::from(w)))
                .fold(0u64, u64::saturating_add);
            if deg < below {
                r.terms.insert(m.clone(), c.clone());
            }
        }
        r
    }
}

impl<F: ExactField + fmt::Display> fmt::Display for Poly<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return f.write_str("0");
        }
        let mut first = true;
        for (m, c) in self.terms.iter().rev() {
            if !first {
                f.write_str(" + ")?;
            }
            first = false;
            write!(f, "({c})")?;
            for (i, e) in m.iter().enumerate() {
                if *e > 0 {
                    write!(f, "·x{i}^{e}")?;
                }
            }
        }
        Ok(())
    }
}
