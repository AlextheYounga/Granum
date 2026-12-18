use crate::checker::common::J;
use crate::library::mpoly;
use crate::{ErrorCode, ExactField, FormatError, Rat};

use super::domains::{Dom, QCtx, QW};
use super::eval::eval;
use super::symbolic_domain::{sym_env, SymEnv};
use super::value::{scalar, Fail, R};

fn sos_terms(se: &SymEnv, j: Option<&J>) -> R<mpoly::Sos<Rat>> {
    let mut terms = Vec::new();
    let Some(arr_j) = j else { return Ok(mpoly::Sos { terms }) };
    let J::Arr(items) = arr_j else {
        return Err(Fail::Format(FormatError::new("sos squares must be an array")));
    };
    for t in items {
        let cj = t.get("c").ok_or_else(|| Fail::Format(FormatError::new("sos term missing 'c'")))?;
        let sj = t.get("s").ok_or_else(|| Fail::Format(FormatError::new("sos term missing 's'")))?;
        let k = QW::lit(&QCtx { grain: 'Q', lim: None }, cj)?.r;
        terms.push((k, scalar(&eval(&se.ctx, &se.env, sj.str())?)?.f));
    }
    Ok(mpoly::Sos { terms })
}

/// `sos`: every `claims_nonneg` target has the stated SOS certificate.
pub(super) fn m_sos(c: &J) -> R<()> {
    let se = sym_env(c)?;
    let cert = c.get("certificate").unwrap_or(&J::Null);
    let ev = |s: &str| -> R<mpoly::RatFn<Rat>> { Ok(scalar(&eval(&se.ctx, &se.env, s)?)?.f) };
    let multiplier = match cert.get("multiplier") {
        Some(m) => ev(m.str())?,
        None => mpoly::RatFn::from_int(&(), 1)?,
    };
    let multiplier_sos = match cert.get("multiplier_sos") {
        Some(j) => Some(sos_terms(&se, Some(j))?),
        None => None,
    };
    let mut constraints = Vec::new();
    if let Some(cs) = cert.get("constraints") {
        let J::Arr(items) = cs else {
            return Err(Fail::Format(FormatError::new("certificate.constraints must be an array")));
        };
        for g in items {
            let gj = g.get("g").ok_or_else(|| Fail::Format(FormatError::new("constraint item missing 'g'")))?;
            constraints.push((ev(gj.str())?, sos_terms(&se, g.get("squares"))?));
        }
    }
    let uses = cert.get("uses_hypotheses").map(J::arr).unwrap_or(&[]).iter().map(|u| ev(u.str())).collect::<R<_>>()?;
    let sc = mpoly::SosCert {
        multiplier,
        multiplier_sos,
        squares: sos_terms(&se, cert.get("squares"))?,
        constraints,
        uses_hypotheses: uses,
    };
    let declared_nz: Vec<mpoly::RatFn<Rat>> = se.nonzero.iter().map(|x| x.f.clone()).collect();
    let declared_nonneg: Vec<mpoly::RatFn<Rat>> = match c.get("assumptions_nonneg") {
        None => Vec::new(),
        Some(J::Arr(xs)) => xs.iter().map(|x| ev(x.str())).collect::<R<_>>()?,
        Some(_) => return Err(Fail::Format(FormatError::new("assumptions_nonneg must be an array of expressions"))),
    };
    let Some(J::Arr(claims)) = c.get("claims_nonneg") else {
        return Err(Fail::Format(FormatError::new("sos: 'claims_nonneg' must be a non-empty array")));
    };
    if claims.is_empty() {
        return Err(Fail::Format(FormatError::new("sos: 'claims_nonneg' must be non-empty")));
    }
    for t in claims {
        mpoly::sos_check(&ev(t.str())?, &sc, &declared_nz, &declared_nonneg)?;
    }
    Ok(())
}

/// 1024-bit BigInt coefficient overflow in the symbolic engine is a v0 backing limit, not a verdict.
pub(super) fn symbolic(r: R<()>) -> R<()> {
    match r {
        Err(Fail::Kernel(e)) if e.code == ErrorCode::Overflow => {
            Err(Fail::Unsupported(format!("1024-bit BigInt coefficient overflow in symbolic engine: {e}")))
        }
        o => o,
    }
}

// ----------------------------------------------------------------------------- methods
