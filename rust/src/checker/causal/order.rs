use super::compute::{check_expect, new_ctx, run_lets};
use super::value::{ferr, kerr, m, rel_of, show, slot_fail, Fail, CV, R};
use crate::checker::common::{self, spec_v02_shapes, J};
use crate::{conv_pair, ErrorCode, Order, Order2D, Perm, Rel, StrictOrder};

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
