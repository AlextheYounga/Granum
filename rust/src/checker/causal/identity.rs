use super::compute::{new_ctx, run_lets};
use super::value::{ferr, sym_of, Fail, CV, R};
use crate::checker::common::J;
use crate::library::mpoly::{self, Poly, RatFn};
use crate::{ErrorCode, KernelError};

pub(super) fn m_identity(c: &J) -> R<()> {
    for key in ["certificate", "field_p", "truncate", "series"] {
        if c.get(key).is_some() {
            return Err(Fail::U(format!("causal identity does not support algebra field '{key}'")));
        }
    }
    let Some(J::Arr(claims)) = c.get("claims") else {
        return ferr("identity: 'claims' must be a non-empty array of [lhs, rhs] pairs");
    };
    if claims.is_empty() {
        return ferr("identity: 'claims' must be non-empty");
    }
    let mut cx = new_ctx(c)?;
    for (i, v) in c.get("vars").map(J::arr).unwrap_or(&[]).iter().enumerate() {
        cx.env.insert(v.str().to_string(), CV::Sym(RatFn::poly(Poly::var(&(), i)?)?));
    }
    let mut deferred_nz: Vec<&str> = Vec::new();
    for h in c.get("nonzero").map(J::arr).unwrap_or(&[]) {
        match cx.eval_str(h.str()) {
            Ok(v) => {
                let rf = sym_of(&v)?;
                if rf.num().is_zero_poly() {
                    return Err(Fail::K(KernelError::new(
                        ErrorCode::DivisionByZero,
                        format!("nonzero hypothesis {} is identically zero", h.str()),
                    )));
                }
                cx.sym_nonzero.push(rf.num().clone());
            }
            Err(Fail::M(_)) => deferred_nz.push(h.str()),
            Err(e) => return Err(e),
        }
    }
    run_lets(&mut cx, c)?;
    for hs in deferred_nz {
        let rf = sym_of(&cx.eval_str(hs)?)?;
        if rf.num().is_zero_poly() {
            return Err(Fail::K(KernelError::new(
                ErrorCode::DivisionByZero,
                format!("nonzero hypothesis {hs} is identically zero"),
            )));
        }
        cx.sym_nonzero.push(rf.num().clone());
    }
    for cl in claims {
        let J::Arr(pair) = cl else {
            return ferr("identity: each claim must be a [lhs, rhs] pair");
        };
        if pair.len() != 2 {
            return ferr("identity: each claim must be a [lhs, rhs] pair");
        }
        let (l, r) = (sym_of(&cx.eval_str(pair[0].str())?)?, sym_of(&cx.eval_str(pair[1].str())?)?);
        mpoly::identity(&l, &r)?;
    }
    Ok(())
}
