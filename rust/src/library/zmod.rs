//! `Zmod[n]`: integers modulo `n` (library type, like `Rat`; spec §2.1).
//! Canonical residues `0 … n−1`. Division by `a` needs an **inverse witness**
//! `u` with `a·u ≡ 1 (mod n)`, checked by multiplying it out; that
//! multiplication is the trusted step. A witness may be supplied, or computed
//! (extended Euclid, untrusted search), but it is accepted only after the
//! check. For composite `n` the nonzero/factor rules of §3.3 do not apply
//! (`2·3 = 0` in Z/6), so this unit rule is the only divisor rule.

use crate::kernel::error::{err, ErrorCode, KResult};

/// An element of Z/n.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Zmod {
    n: u64,
    v: u64,
}

fn mulmod(a: u64, b: u64, n: u64) -> u64 {
    // u128 product of two u64 values cannot overflow; n ≥ 1.
    let prod = u128::from(a).saturating_mul(u128::from(b)); // exact: < 2^128
    u64::try_from(prod.checked_rem(u128::from(n)).unwrap_or(0)).unwrap_or(0)
}

impl Zmod {
    /// A canonical residue `0 ≤ v < n`, `n ≥ 1` (else `NotCanonical`).
    pub fn new(n: u64, v: u64) -> KResult<Zmod> {
        if n == 0 || v >= n {
            return err(ErrorCode::NotCanonical, format!("{v} is not a canonical residue mod {n}"));
        }
        Ok(Zmod { n, v })
    }

    /// Reduce any integer mod `n` (`n ≥ 1`).
    pub fn reduce(n: u64, x: i128) -> KResult<Zmod> {
        if n == 0 {
            return err(ErrorCode::NotCanonical, "modulus 0");
        }
        let r = x.rem_euclid(i128::from(n));
        Zmod::new(n, u64::try_from(r).unwrap_or(0))
    }

    /// Residue value.
    pub fn value(self) -> u64 {
        self.v
    }

    /// Modulus.
    pub fn modulus(self) -> u64 {
        self.n
    }

    fn same(self, o: Zmod) -> KResult<()> {
        if self.n != o.n {
            return err(ErrorCode::GrainMismatch, format!("Z/{} vs Z/{}", self.n, o.n));
        }
        Ok(())
    }

    /// `a + b`.
    pub fn add(self, o: Zmod) -> KResult<Zmod> {
        self.same(o)?;
        let s = u128::from(self.v).saturating_add(u128::from(o.v)).checked_rem(u128::from(self.n)).unwrap_or(0);
        Zmod::new(self.n, u64::try_from(s).unwrap_or(0))
    }

    /// `a × b`.
    pub fn mul(self, o: Zmod) -> KResult<Zmod> {
        self.same(o)?;
        Zmod::new(self.n, mulmod(self.v, o.v, self.n))
    }

    /// Untrusted search for an inverse (extended Euclid). `None` if `a` is not a unit.
    pub fn find_inverse(self) -> Option<Zmod> {
        let (mut r0, mut r1) = (i128::from(self.n), i128::from(self.v));
        let (mut t0, mut t1) = (0i128, 1i128);
        // |r|, |t| ≤ n < 2^64, so the i128 operations cannot overflow; checked anyway.
        while r1 != 0 {
            let q = r0.checked_div(r1)?;
            (r0, r1) = (r1, r0.checked_sub(q.checked_mul(r1)?)?);
            (t0, t1) = (t1, t0.checked_sub(q.checked_mul(t1)?)?);
        }
        if r0 != 1 {
            return None;
        }
        Zmod::reduce(self.n, t0).ok()
    }

    /// `self / d` given an inverse witness `u` for `d` (computed if `None`).
    /// The witness is accepted only if `d·u ≡ 1 (mod n)` (multiplied out). A
    /// supplied witness that fails is `CertificateInvalid[witness]` (a supplied
    /// witness failing its existential predicate); no unit found by the
    /// (untrusted) search is `DivisionByZero`.
    pub fn div(self, d: Zmod, witness: Option<Zmod>) -> KResult<Zmod> {
        self.same(d)?;
        let supplied = witness.is_some();
        let Some(u) = witness.or_else(|| d.find_inverse()) else {
            return err(ErrorCode::DivisionByZero, format!("{} is not a unit mod {}", d.v, d.n));
        };
        d.same(u)?;
        let one = u64::from(self.n != 1); // 1 mod n
        if d.mul(u)?.v != one {
            let msg = format!("inverse witness {} fails: {}·{} ≢ 1 (mod {})", u.v, d.v, u.v, d.n);
            if supplied {
                return crate::kernel::error::cert_err(crate::kernel::error::CertDetail::Witness, msg);
            }
            return err(ErrorCode::DivisionByZero, msg);
        }
        self.mul(u)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_rule_in_z6() {
        let z = |v| Zmod::new(6, v).unwrap();
        // 5 is a unit: 5·5 = 25 ≡ 1; 1/5 = 5.
        assert_eq!(z(1).div(z(5), None).unwrap(), z(5));
        assert_eq!(z(1).div(z(5), Some(z(5))).unwrap(), z(5));
        // wrong witness is rejected by the multiply-out check
        assert_eq!(
            z(1).div(z(5), Some(z(2))).unwrap_err().code,
            ErrorCode::CertificateInvalid(crate::kernel::error::CertDetail::Witness)
        );
        // 2 and 3 are nonzero but not units (2·3 = 0): no division
        assert_eq!(z(2).mul(z(3)).unwrap(), z(0));
        assert_eq!(z(1).div(z(2), None).unwrap_err().code, ErrorCode::DivisionByZero);
        assert_eq!(
            z(1).div(z(3), Some(z(3))).unwrap_err().code,
            ErrorCode::CertificateInvalid(crate::kernel::error::CertDetail::Witness)
        );
        assert_eq!(z(1).div(z(3), None).unwrap_err().code, ErrorCode::DivisionByZero);
        assert_eq!(Zmod::new(6, 6).unwrap_err().code, ErrorCode::NotCanonical);
        assert_eq!(Zmod::reduce(7, -1).unwrap().value(), 6);
        assert_eq!(Zmod::new(7, 3).unwrap().add(Zmod::new(5, 1).unwrap()).unwrap_err().code, ErrorCode::GrainMismatch);
    }
}
