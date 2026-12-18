//! Prime fields `F[p]` (spec §2.1): canonical residues `0 … p−1`, declared
//! unsigned width `w` with `p − 1 < 2^w` (else `Overflow`). Widths do not grow.
//! Division requires a [`NonZero`] divisor.

use super::error::{err, overflow, CertDetail, ErrorCode, KResult};
use super::scalar::{IsZero, NonZero};

/// The declared field `F[p]` of width `w`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Field {
    p: u64,
    w: u32,
}

fn mul_mod(a: u64, b: u64, m: u64) -> u64 {
    let prod = u128::from(a).saturating_mul(u128::from(b));
    let rem = prod.checked_rem(u128::from(m)).unwrap_or(0);
    u64::try_from(rem).unwrap_or(0)
}

fn pow_mod(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut acc = 1u64.checked_rem(m).unwrap_or(0);
    base = base.checked_rem(m).unwrap_or(0);
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_mod(acc, base, m);
        }
        exp >>= 1;
        if exp > 0 {
            base = mul_mod(base, base, m);
        }
    }
    acc
}

/// Deterministic 7-base Miller–Rabin primality test (proven exact for all `u64`,
/// Sinclair 2011; zero floats, zero square roots, `O(log^3 n)`).
pub fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    const SMALL: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for p in SMALL {
        if n == p {
            return true;
        }
        if n.checked_rem(p) == Some(0) {
            return false;
        }
    }
    let n1 = n.saturating_sub(1);
    let s = n1.trailing_zeros();
    let d = n1 >> s;
    const BASES: [u64; 7] = [2, 325, 9375, 28_178, 450_775, 9_780_504, 1_795_265_022];
    for base in BASES {
        let a = base.checked_rem(n).unwrap_or(0);
        if a == 0 {
            continue;
        }
        let mut x = pow_mod(a, d, n);
        if x == 1 || x == n1 {
            continue;
        }
        let mut witness = true;
        for _ in 1..s {
            x = mul_mod(x, x, n);
            if x == n1 {
                witness = false;
                break;
            }
        }
        if witness {
            return false;
        }
    }
    true
}

impl Field {
    /// Declare `F[p]` with width `w`. `p` must be prime (`CertificateInvalid`)
    /// and `p − 1 < 2^w` (`Overflow`).
    pub fn new(p: u64, w: u32) -> KResult<Field> {
        if !is_prime(p) {
            // "no factor d with d*d <= p" is a bounded universal claim: tag `grid`.
            return err(
                ErrorCode::CertificateInvalid(CertDetail::Grid),
                format!("{p} is not prime: the no-factor grid check fails"),
            );
        }
        if w == 0 || w > 64 {
            return err(ErrorCode::WidthMismatch, format!("F[p] width {w} outside 1..=64"));
        }
        let fits = w == 64 || p.saturating_sub(1) >> w == 0;
        if !fits {
            return err(ErrorCode::Overflow, format!("F_{p} does not fit in {w} unsigned bits"));
        }
        Ok(Field { p, w })
    }

    /// The modulus.
    pub fn p(self) -> u64 {
        self.p
    }

    /// The declared width.
    pub fn width(self) -> u32 {
        self.w
    }

    /// A canonical literal; `v ∉ 0..p` is `NotCanonical`.
    pub fn elem(self, v: u64) -> KResult<Fp> {
        if v >= self.p {
            return err(ErrorCode::NotCanonical, format!("{v} is not a canonical element of F_{}", self.p));
        }
        Ok(Fp { v, f: self })
    }

    /// The residue of an integer (an explicit reduction, not a literal).
    pub fn reduce(self, n: i128) -> Fp {
        let p = i128::from(self.p);
        let r = n.checked_rem_euclid(p).unwrap_or(0);
        Fp { v: u64::try_from(r).unwrap_or(0), f: self }
    }
}

/// An element of `F[p]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fp {
    v: u64,
    f: Field,
}

impl IsZero for Fp {
    fn is_zero(&self) -> bool {
        self.v == 0
    }
}

impl Fp {
    /// Canonical residue.
    pub fn value(self) -> u64 {
        self.v
    }

    /// Its field.
    pub fn field(self) -> Field {
        self.f
    }

    fn same(self, o: Fp) -> KResult<()> {
        if self.f != o.f {
            return err(ErrorCode::WidthMismatch, format!("F_{} vs F_{}", self.f.p, o.f.p));
        }
        Ok(())
    }

    fn mk(self, v: u128) -> KResult<Fp> {
        let r = v.checked_rem(u128::from(self.f.p)).ok_or_else(|| overflow("F_p"))?;
        Ok(Fp { v: u64::try_from(r).map_err(|_| overflow("F_p"))?, f: self.f })
    }

    /// `a + b`.
    pub fn add(self, o: Fp) -> KResult<Fp> {
        self.same(o)?;
        self.mk(u128::from(self.v).saturating_add(u128::from(o.v)))
    }

    /// `a − b`.
    pub fn sub(self, o: Fp) -> KResult<Fp> {
        self.same(o)?;
        self.mk(u128::from(self.v).saturating_add(u128::from(self.f.p)).saturating_sub(u128::from(o.v)))
    }

    /// `−a`.
    pub fn neg(self) -> Fp {
        Fp { v: if self.v == 0 { 0 } else { self.f.p.saturating_sub(self.v) }, f: self.f }
    }

    /// `a × b`.
    pub fn mul(self, o: Fp) -> KResult<Fp> {
        self.same(o)?;
        self.mk(u128::from(self.v).saturating_mul(u128::from(o.v)))
    }

    /// `a ^ k` by square-and-multiply.
    pub fn pow(self, mut k: u64) -> KResult<Fp> {
        let mut base = self;
        let mut acc = self.f.reduce(1);
        while k > 0 {
            if k & 1 == 1 {
                acc = acc.mul(base)?;
            }
            base = base.mul(base)?;
            k >>= 1;
        }
        Ok(acc)
    }

    /// `a / b` for a proven-nonzero `b` (inverse by Fermat: `b^(p−2)`).
    pub fn div(self, b: &NonZero<Fp>) -> KResult<Fp> {
        let b = *b.get();
        self.same(b)?;
        self.mul(b.pow(self.f.p.saturating_sub(2))?)
    }

    /// `nz?(a)`.
    pub fn nz(self) -> Option<NonZero<Fp>> {
        NonZero::new(self)
    }
}

impl core::fmt::Display for Fp {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{} (mod {})", self.v, self.f.p)
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn field_rules() {
        let f = Field::new(13, 4).unwrap();
        assert_eq!(f.elem(13).unwrap_err().code, ErrorCode::NotCanonical);
        assert_eq!(Field::new(23, 4).unwrap_err().code, ErrorCode::Overflow);
        assert_eq!(Field::new(15, 4).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Grid));
        assert_eq!(Field::new(4_294_967_297, 64).unwrap_err().code, ErrorCode::CertificateInvalid(CertDetail::Grid)); // 641 · 6700417
        assert!(is_prime(4_294_967_291) && !is_prime(1) && is_prime(2) && !is_prime(u64::MAX));
        // Large 64-bit prime completes instantaneously via deterministic 7-base Miller-Rabin.
        assert!(is_prime(u64::MAX - 58)); // 2^64 - 59
        assert!(!is_prime(561) && !is_prime(341_550_071_728_321));
        let a = f.elem(5).unwrap();
        let b = f.elem(9).unwrap();
        assert_eq!(a.add(b).unwrap().value(), 1);
        assert_eq!(a.sub(b).unwrap().value(), 9);
        assert_eq!(a.mul(b).unwrap().value(), 6);
        let q = a.div(&b.nz().unwrap()).unwrap();
        assert_eq!(q.mul(b).unwrap(), a);
        assert!(f.elem(0).unwrap().nz().is_none());
        // UH-04: in F_23, 1/4 = 6 and 1/2 = 12.
        let g = Field::new(23, 5).unwrap();
        let one = g.elem(1).unwrap();
        assert_eq!(one.div(&g.elem(4).unwrap().nz().unwrap()).unwrap().value(), 6);
        assert_eq!(one.div(&g.elem(2).unwrap().nz().unwrap()).unwrap().value(), 12);
    }
}
