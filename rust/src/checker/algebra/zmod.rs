use std::fmt;
use std::rc::Rc;

use crate::checker::common::J;
use crate::kernel::error::KResult;
use crate::kernel::scalar::IsZero;
use crate::{ErrorCode, ExactField, FormatError, KernelError, NonZero};

use super::compute::compute;
use super::domains::Dom;
use super::value::{Fail, R};

/// Z/n (library `Zmod`) as a runner domain. Division uses the entry's
/// `inverse_witness` [[a, u], ...] when one is supplied for the divisor, else a
/// computed one; either way only the multiply-out `a·u ≡ 1` is trusted.
#[derive(Clone, PartialEq, Eq)]
struct ZCtx {
    n: u64,
    witnesses: Rc<Vec<(u64, u64)>>,
}

#[derive(Clone)]
struct ZW {
    z: crate::library::zmod::Zmod,
    c: ZCtx,
}

impl IsZero for ZW {
    fn is_zero(&self) -> bool {
        self.z.value() == 0
    }
}

impl ExactField for ZW {
    type Ctx = ZCtx;
    fn ctx(&self) -> ZCtx {
        self.c.clone()
    }
    fn from_int(c: &ZCtx, n: i128) -> KResult<ZW> {
        Ok(ZW { z: crate::library::zmod::Zmod::reduce(c.n, n)?, c: c.clone() })
    }
    fn add(&self, o: &ZW) -> KResult<ZW> {
        Ok(ZW { z: self.z.add(o.z)?, c: self.c.clone() })
    }
    fn sub(&self, o: &ZW) -> KResult<ZW> {
        self.add(&o.neg()?)
    }
    fn mul(&self, o: &ZW) -> KResult<ZW> {
        Ok(ZW { z: self.z.mul(o.z)?, c: self.c.clone() })
    }
    fn neg(&self) -> KResult<ZW> {
        ZW::from_int(&self.c, i128::from(self.c.n - self.z.value()))
    }
    fn div(&self, d: &NonZero<ZW>) -> KResult<ZW> {
        let d = d.get();
        let w = self.c.witnesses.iter().find(|(a, _)| *a == d.z.value()).map(|&(_, u)| u);
        let w = match w {
            Some(u) => Some(crate::library::zmod::Zmod::reduce(self.c.n, i128::from(u))?),
            None => None,
        };
        Ok(ZW { z: self.z.div(d.z, w)?, c: self.c.clone() })
    }
    fn eq_exact(&self, o: &ZW) -> bool {
        self.z.value() == o.z.value()
    }
}

impl fmt::Display for ZW {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.z.value())
    }
}

impl Dom for ZW {
    fn lit(c: &ZCtx, v: &J) -> KResult<ZW> {
        let n = match v {
            J::Str(s) => s.trim().parse::<i128>().ok(),
            _ => v.int(),
        }
        .ok_or_else(|| KernelError::new(ErrorCode::NotCanonical, "non-integer Z/n literal"))?;
        if n < 0 || n >= i128::from(c.n) {
            return Err(KernelError::new(ErrorCode::NotCanonical, format!("{n} not canonical mod {}", c.n)));
        }
        ZW::from_int(c, n)
    }
    fn to_int(&self) -> Option<i128> {
        Some(i128::from(self.z.value()))
    }
    fn ge0(&self) -> bool {
        true
    }
}

pub(super) fn m_compute_zmod(c: &J, d: &J) -> R<()> {
    let nj = d.get("n").ok_or_else(|| Fail::Format(FormatError::new("Zmod needs n")))?;
    let n_i128 = nj
        .int()
        .ok_or_else(|| Fail::Kernel(KernelError::new(ErrorCode::Overflow, "Zmod modulus n out of u64 range")))?;
    let n = u64::try_from(n_i128).map_err(|_| {
        Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("Zmod modulus {n_i128} out of u64 range")))
    })?;
    let mut witnesses = Vec::new();
    for pair in c.get("inverse_witness").map(J::arr).unwrap_or(&[]) {
        let p = pair.arr();
        if p.len() != 2 {
            return Err(Fail::Format(FormatError::new("inverse_witness entry must be a 2-element array")));
        }
        let a_i = p[0].int().ok_or_else(|| {
            Fail::Kernel(KernelError::new(ErrorCode::Overflow, "inverse_witness entry out of u64 range"))
        })?;
        let b_i = p[1].int().ok_or_else(|| {
            Fail::Kernel(KernelError::new(ErrorCode::Overflow, "inverse_witness entry out of u64 range"))
        })?;
        let a = u64::try_from(a_i).map_err(|_| {
            Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("inverse_witness {a_i} out of u64 range")))
        })?;
        let b = u64::try_from(b_i).map_err(|_| {
            Fail::Kernel(KernelError::new(ErrorCode::Overflow, format!("inverse_witness {b_i} out of u64 range")))
        })?;
        witnesses.push((a, b));
    }
    compute::<ZW>(&ZCtx { n, witnesses: Rc::new(witnesses) }, c)
}

// ----------------------------------------------------------------------------- typed compute
