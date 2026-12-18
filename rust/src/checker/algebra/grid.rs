use std::collections::BTreeMap;

use crate::checker::common::J;
use crate::kernel::error::KResult;
use crate::library::mpoly;
use crate::{ErrorCode, FormatError, Fp, KernelError};

use super::compute::with_domain;
use super::domains::{Dom, QW};
use super::eval::{eval, run_lets};
use super::value::{scalar, Fail, R, V};

pub(super) fn m_grid(c: &J) -> R<()> {
    with_domain(c.get("domain"), |q| grid::<QW>(&q, c), |f| grid::<Fp>(&f, c))
}

fn grid<F: Dom>(ctx: &F::Ctx, c: &J) -> R<()> {
    // Bounded quantifiers only: every range must be a finite integer box.
    let mut names = Vec::new();
    let mut ranges = Vec::new();
    for (k, v) in
        c.get("ranges").ok_or_else(|| Fail::Format(FormatError::new("grid: missing required 'ranges'")))?.obj()
    {
        match (v.arr().first().and_then(J::int), v.arr().get(1).and_then(J::int)) {
            (Some(lo), Some(hi)) if v.arr().len() == 2 => {
                names.push(k.clone());
                ranges.push((lo, hi));
            }
            _ => {
                return Err(KernelError::new(
                    ErrorCode::UnboundedQuantifier,
                    format!("range of {k} is not a finite box"),
                )
                .into());
            }
        }
    }
    let exp = c.get("expect").ok_or_else(|| Fail::Format(FormatError::new("grid: missing required 'expect'")))?;
    let checked_i = exp
        .get("checked")
        .and_then(J::int)
        .ok_or_else(|| Fail::Format(FormatError::new("grid.expect: missing integer 'checked'")))?;
    let skipped_i = exp
        .get("skipped")
        .and_then(J::int)
        .ok_or_else(|| Fail::Format(FormatError::new("grid.expect: missing integer 'skipped'")))?;
    let want = mpoly::GridCounts {
        checked: u128::try_from(checked_i)
            .map_err(|_| Fail::Format(FormatError::new("grid.expect.checked must be >= 0")))?,
        skipped: u128::try_from(skipped_i)
            .map_err(|_| Fail::Format(FormatError::new("grid.expect.skipped must be >= 0")))?,
    };
    let side: std::cell::RefCell<Option<Fail>> = std::cell::RefCell::new(None);
    let point = |pt: &[i128]| -> KResult<mpoly::GridPoint> {
        let r = (|| -> R<mpoly::GridPoint> {
            let mut env = BTreeMap::new();
            for (name, v) in names.iter().zip(pt) {
                env.insert(name.clone(), V::S(F::from_int(ctx, *v)?));
            }
            for s in c.get("skip_if_zero").map(J::arr).unwrap_or(&[]) {
                if scalar(&eval(ctx, &env, s.str())?)?.is_zero() {
                    return Ok(mpoly::GridPoint::Skip);
                }
            }
            run_lets(ctx, c.get("let").unwrap_or(&J::Null), &mut env)?;
            for s in c.get("claims_nonneg").map(J::arr).unwrap_or(&[]) {
                if !scalar(&eval(ctx, &env, s.str())?)?.ge0() {
                    return Ok(mpoly::GridPoint::Checked(false));
                }
            }
            Ok(mpoly::GridPoint::Checked(true))
        })();
        match r {
            Ok(g) => Ok(g),
            Err(Fail::Kernel(e)) => Err(e),
            Err(other) => {
                *side.borrow_mut() = Some(other);
                Err(KernelError::new(ErrorCode::NotCanonical, "runner-side failure"))
            }
        }
    };
    match mpoly::grid_check(&ranges, want, point) {
        Ok(_) => Ok(()),
        Err(e) => match side.into_inner() {
            Some(f) => Err(f),
            None => {
                let mut e = e;
                if let Some(pt) = &e.counterexample {
                    let named: Vec<String> = names.iter().zip(pt).map(|(n, v)| format!("{n}={v}")).collect();
                    e.detail = format!("{} [{}]", e.detail, named.join(", "));
                }
                Err(e.into())
            }
        },
    }
}
