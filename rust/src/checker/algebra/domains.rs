use std::fmt;

use crate::checker::common::J;
use crate::kernel::error::KResult;
use crate::kernel::scalar::IsZero;
use crate::{ErrorCode, ExactField, Field, FormatError, Fp, KernelError, NonZero, Rat};

use super::value::{Fail, R};

/// Closed-width rational/integer domain (suite `QDomain`): every intermediate's
/// numerator and denominator must fit signed `w` bits, and the grain (Q/Z/N) is
/// enforced. Built on the library `Rat`.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct QCtx {
    pub(super) grain: char,
    pub(super) lim: Option<crate::BigInt>,
}

#[derive(Debug, Clone)]
pub(super) struct QW {
    pub(super) r: Rat,
    pub(super) c: QCtx,
}

impl IsZero for QW {
    fn is_zero(&self) -> bool {
        self.r.is_zero()
    }
}

pub(super) fn chk(c: QCtx, r: Rat) -> KResult<QW> {
    if c.grain != 'Q' && !r.is_integer() {
        return Err(KernelError::new(ErrorCode::NotInGrain, format!("{r} is not an integer (grain {})", c.grain)));
    }
    if c.grain == 'N' && r.is_neg() {
        return Err(KernelError::new(ErrorCode::NotInGrain, format!("{r} is negative (grain N)")));
    }
    if let Some(lim) = c.lim {
        if r.num_big().abs() > lim || r.den_big() > lim {
            return Err(KernelError::new(ErrorCode::Overflow, format!("{r} exceeds the domain width")));
        }
    }
    Ok(QW { r, c })
}

impl ExactField for QW {
    type Ctx = QCtx;
    fn ctx(&self) -> QCtx {
        self.c
    }
    fn from_int(c: &QCtx, n: i128) -> KResult<QW> {
        chk(*c, Rat::from_int(n))
    }
    fn add(&self, o: &QW) -> KResult<QW> {
        chk(self.c, self.r.add(o.r)?)
    }
    fn sub(&self, o: &QW) -> KResult<QW> {
        chk(self.c, self.r.sub(o.r)?)
    }
    fn mul(&self, o: &QW) -> KResult<QW> {
        chk(self.c, self.r.mul(o.r)?)
    }
    fn neg(&self) -> KResult<QW> {
        chk(self.c, self.r.neg()?)
    }
    fn div(&self, d: &NonZero<QW>) -> KResult<QW> {
        let nz = d.get().r.nz().ok_or_else(|| KernelError::new(ErrorCode::DivisionByZero, "÷0"))?;
        chk(self.c, self.r.div(&nz)?)
    }
    fn eq_exact(&self, o: &QW) -> bool {
        self.r == o.r
    }
}

impl fmt::Display for QW {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.r)
    }
}

/// Extra operations the runner needs from a domain.
pub(super) trait Dom: ExactField + fmt::Display {
    fn lit(c: &Self::Ctx, v: &J) -> KResult<Self>;
    fn to_int(&self) -> Option<i128>;
    fn ge0(&self) -> bool;
    /// The exact rational, for Est comparisons (v0.2); None outside Q/Z/N.
    fn to_rat(&self) -> Option<Rat> {
        None
    }
}

pub(super) fn parse_rat_str(s: &str) -> KResult<Rat> {
    match s.split_once('/') {
        Some((n, d)) => {
            let num = crate::BigInt::from_decimal(n.trim())?;
            let den = crate::BigInt::from_decimal(d.trim())?;
            Rat::ratio_big(num, den)
        }
        None => crate::BigInt::from_decimal(s.trim()).map(Rat::from_bigint),
    }
}

impl Dom for QW {
    fn lit(c: &QCtx, v: &J) -> KResult<QW> {
        let r = match v {
            J::Num(s) | J::Str(s) => {
                if s.contains('.') || s.contains('e') || s.contains('E') {
                    return Err(KernelError::new(
                        ErrorCode::FloatLiteral,
                        format!("float/decimal literal {v:?} is forbidden"),
                    ));
                }
                parse_rat_str(s)?
            }
            _ => return Err(KernelError::new(ErrorCode::NotInGrain, format!("non-numeric rational literal {v:?}"))),
        };
        chk(*c, r)
    }
    fn to_int(&self) -> Option<i128> {
        self.r.is_integer().then(|| self.r.num_i128()).flatten()
    }
    fn ge0(&self) -> bool {
        self.r.is_nonneg()
    }
    fn to_rat(&self) -> Option<Rat> {
        Some(self.r)
    }
}

impl Dom for Fp {
    fn lit(f: &Field, v: &J) -> KResult<Fp> {
        let n = match v {
            J::Str(s) => s.trim().parse::<i128>().ok(),
            _ => v.int(),
        }
        .ok_or_else(|| KernelError::new(ErrorCode::NotCanonical, "non-integer F_p literal"))?;
        let n =
            u64::try_from(n).map_err(|_| KernelError::new(ErrorCode::NotCanonical, format!("{n} not canonical")))?;
        f.elem(n)
    }
    fn to_int(&self) -> Option<i128> {
        Some(i128::from(self.value()))
    }
    fn ge0(&self) -> bool {
        true
    }
}

// ----------------------------------------------------------------------------- evaluation

pub(super) fn parse_domain_width(d: &J) -> R<Option<u32>> {
    match d.get("width") {
        None => Ok(None),
        Some(wj) => {
            let J::Num(raw) = wj else {
                return Err(Fail::Format(FormatError::new("domain.width must be an integer")));
            };
            let Some(w_i) = wj.int() else {
                return Err(Fail::Kernel(KernelError::new(
                    ErrorCode::Overflow,
                    format!("domain.width {raw} exceeds integer range"),
                )));
            };
            let w32 = u32::try_from(w_i).map_err(|_| {
                Fail::Kernel(KernelError::new(ErrorCode::WidthMismatch, format!("width {w_i} out of range")))
            })?;
            Ok(Some(w32))
        }
    }
}

pub(super) fn parse_qctx(d: Option<&J>) -> R<QCtx> {
    let grain = match d.and_then(|d| d.get("grain")) {
        None => "Q",
        Some(J::Str(s)) => s.as_str(),
        Some(_) => return Err(Fail::Format(FormatError::new("domain.grain must be a string"))),
    };
    let g = match grain {
        "Q" => 'Q',
        "Z" => 'Z',
        "N" => 'N',
        other => return Err(Fail::Format(FormatError::new(format!("unknown domain.grain '{other}'")))),
    };
    let width = match d {
        Some(dj) => parse_domain_width(dj)?,
        None => None,
    };
    let lim = match width {
        Some(w32) => {
            if g == 'N' {
                Some(crate::BigInt::unsigned_limit(w32)?)
            } else {
                Some(crate::BigInt::signed_limit(w32)?)
            }
        }
        None => None,
    };
    Ok(QCtx { grain: g, lim })
}
