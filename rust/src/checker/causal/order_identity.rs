use super::compare::{check_expect, new_ctx, run_lets, slot_fail};
use super::values::{ferr, kerr, m, rel_of, show, sym_of, Fail, CV, R};
use crate::checker::common::{self, spec_v02_shapes, J};
use crate::library::mpoly::{self, Poly, RatFn};
use crate::{conv_pair, ErrorCode, KernelError, Order, Order2D, Perm, Rel, StrictOrder};

/// v0.2 `order`: slot R (bare matrix | construct; reflexive, or strict with
/// `strict: true`), optional `strict_form` (bare matrix | {construct}; strict
/// slot, path `order.strict_form`, OQ-C8). The sealed order is
/// bound as `R` for `let`/`expect` (reserved in this form).
pub(super) fn m_order_v02(c: &J) -> R<()> {
    let mut cx = new_ctx(c)?;
    let strict = matches!(c.get("strict"), Some(J::Bool(true)));
    let sf = c.get("strict_form");
    let (sf_lit, sf_k) = match sf {
        Some(J::Obj(_)) => (None, sf.and_then(|x| x.get("construct"))),
        other => (other, None),
    };
    common::precheck_slot(c.get("R"), c.get("construct"), strict, "order.R").map_err(slot_fail)?;
    if sf.is_some() {
        common::precheck_slot(sf_lit, sf_k, true, "order.strict_form").map_err(slot_fail)?;
    }
    let o = common::fill_slot(c.get("R"), c.get("construct"), strict, "order.R").map_err(slot_fail)?;
    let v = match o {
        common::Sealed::Order(p) => {
            if sf.is_some() {
                let common::Sealed::Strict(s) =
                    common::fill_slot(sf_lit, sf_k, true, "order.strict_form").map_err(slot_fail)?
                else {
                    return kerr(ErrorCode::KindMismatch, "order.strict_form: takes a StrictOrder");
                };
                conv_pair(&p, &s)?;
            }
            CV::Ord(p)
        }
        common::Sealed::Strict(s) => {
            if sf.is_some() {
                return m("strict_form is for reflexive orders");
            }
            CV::Strict(s)
        }
    };
    cx.env.insert("R".into(), v);
    run_lets(&mut cx, c)?;
    check_expect(&cx, c)
}

pub(super) fn m_order(c: &J) -> R<()> {
    if spec_v02_shapes() {
        return m_order_v02(c);
    }
    let mut cx = new_ctx(c)?;
    let p = if let Some(pp) = c.get("perm2d") {
        let rows = pp.arr();
        if rows.len() != 2 {
            return ferr("perm2d must be a 2-element array [sigma, tau]");
        }
        let mut ps = Vec::with_capacity(2);
        for r in rows {
            let mut perm = Vec::new();
            for x in r.arr() {
                let xi = x.int().ok_or_else(|| Fail::F(crate::FormatError::new("perm2d entry must be an integer")))?;
                let xu =
                    usize::try_from(xi).map_err(|_| Fail::F(crate::FormatError::new("perm2d entry must be >= 0")))?;
                perm.push(xu);
            }
            ps.push(perm);
        }
        Order2D::new(Perm::new(ps[0].clone())?, Perm::new(ps[1].clone())?)?.to_order()?
    } else {
        let r = match c.get("R").ok_or_else(|| Fail::F(crate::FormatError::new("check missing required 'R'")))? {
            J::Str(s) => rel_of(&cx.eval_str(s)?)?,
            J::Arr(rows) => {
                let mut m = Vec::with_capacity(rows.len());
                for row in rows {
                    let J::Arr(cells) = row else { return ferr("R matrix row must be an array") };
                    let mut rr = Vec::with_capacity(cells.len());
                    for x in cells {
                        match x {
                            J::Num(_) if x.int() == Some(0) => rr.push(false),
                            J::Num(_) if x.int() == Some(1) => rr.push(true),
                            _ => return ferr("R matrix entries must be 0 or 1"),
                        }
                    }
                    m.push(rr);
                }
                Rel::from_matrix(&m)?
            }
            _ => return ferr("bad R"),
        };
        if matches!(c.get("strict"), Some(J::Bool(true))) {
            StrictOrder::strict_order(r)?;
            return Ok(());
        }
        Order::order(r)?
    };
    if let Some(sf) = c.get("strict_form") {
        let s = match cx.eval_str(sf.str())? {
            CV::Strict(s) => s,
            o => return m(format!("strict_form is not a StrictOrder: {}", show(&o))),
        };
        conv_pair(&p, &s)?;
    }
    cx.env.insert("P".into(), CV::Ord(p));
    run_lets(&mut cx, c)?;
    check_expect(&cx, c)
}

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
