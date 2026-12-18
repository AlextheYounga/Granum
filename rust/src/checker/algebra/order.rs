use crate::checker::common::{self, J};
use crate::{ErrorCode, FormatError, KernelError};

use super::value::{Fail, R};

/// `order`: POCert / SPOCert of `R` (or the 2D order from `perm2d`, PermCert
/// first), plus the `strict_form` conv_pair claim.
pub(super) fn m_order(c: &J) -> R<()> {
    use crate::{conv_pair, Order, Order2D, Perm, StrictOrder};
    let p = if let Some(pp) = c.get("perm2d") {
        let rows = pp.arr();
        if rows.len() != 2 {
            return Err(Fail::Format(FormatError::new("perm2d must be a 2-element array [sigma, tau]")));
        }
        let mut v = Vec::with_capacity(2);
        for r in rows {
            let mut perm = Vec::new();
            for x in r.arr() {
                let xi = x.int().ok_or_else(|| Fail::Format(FormatError::new("perm2d entry must be an integer")))?;
                let xu =
                    usize::try_from(xi).map_err(|_| Fail::Format(FormatError::new("perm2d entry must be >= 0")))?;
                perm.push(xu);
            }
            v.push(perm);
        }
        Order2D::new(Perm::new(v[0].clone())?, Perm::new(v[1].clone())?)?.to_order()?
    } else {
        let rj = c.get("R").ok_or_else(|| Fail::Format(FormatError::new("order: missing required 'R'")))?;
        let r = bits(rj)?;
        if matches!(c.get("strict"), Some(J::Bool(true))) {
            StrictOrder::strict_order(r)?;
            return Ok(());
        }
        Order::order(r)?
    };
    if let Some(sf) = c.get("strict_form") {
        conv_pair(&p, &StrictOrder::strict_order(bits(sf)?)?)?;
    }
    Ok(())
}

fn slot(lit: Option<&J>, k: Option<&J>, strict: bool, name: &str) -> R<common::Sealed> {
    common::fill_slot(lit, k, strict, name).map_err(|e| match e {
        common::SlotErr::Kernel(k) => Fail::Kernel(k),
        common::SlotErr::Unsupported(u) => Fail::Unsupported(u),
        common::SlotErr::Format(f) => Fail::Format(FormatError::new(f)),
    })
}

pub(super) fn bits(j: &J) -> R<crate::Rel> {
    let J::Arr(rows) = j else {
        return Err(Fail::Format(FormatError::new("relation matrix must be a JSON array")));
    };
    let mut m = Vec::with_capacity(rows.len());
    for row in rows {
        let J::Arr(cells) = row else {
            return Err(Fail::Format(FormatError::new("relation matrix row must be a JSON array")));
        };
        let mut r = Vec::with_capacity(cells.len());
        for x in cells {
            match x {
                J::Num(_) if x.int() == Some(0) => r.push(false),
                J::Num(_) if x.int() == Some(1) => r.push(true),
                _ => return Err(Fail::Format(FormatError::new("relation matrix entries must be 0 or 1"))),
            }
        }
        m.push(r);
    }
    Ok(crate::Rel::from_matrix(&m)?)
}

/// v0.2 `order`: R literal or construct (reflexive slot; strict with `strict:
/// true`); `expect` reserved keys R (relation), tests (bit tests of the
/// certificate: n + n(n−1) + n³ reflexive, n + n³ strict), height.
pub(super) fn m_order_v02(c: &J) -> R<()> {
    let strict = matches!(c.get("strict"), Some(J::Bool(true)));
    // strict_form: bare matrix or {construct} (slot order.strict_form, layers
    // strict_form.construct…); kinds of both slots before any certificate
    let sf = c.get("strict_form");
    let (sf_lit, sf_k) = match sf {
        Some(J::Obj(_)) => (None, sf.and_then(|x| x.get("construct"))),
        other => (other, None),
    };
    let pre = |lit, k, st, name: &str| {
        common::precheck_slot(lit, k, st, name).map_err(|e| match e {
            common::SlotErr::Kernel(k) => Fail::Kernel(k),
            common::SlotErr::Unsupported(u) => Fail::Unsupported(u),
            common::SlotErr::Format(f) => Fail::Format(FormatError::new(f)),
        })
    };
    pre(c.get("R"), c.get("construct"), strict, "order.R")?;
    if sf.is_some() {
        pre(sf_lit, sf_k, true, "order.strict_form")?;
    }
    let o = slot(c.get("R"), c.get("construct"), strict, "order.R")?;
    let (rel, refl) = match &o {
        common::Sealed::Order(p) => (p.relation().clone(), p.clone()),
        common::Sealed::Strict(s) => (s.relation().clone(), s.to_reflexive()),
    };
    if sf.is_some() {
        let common::Sealed::Order(p) = &o else {
            return Err(Fail::Mismatch("strict_form is for reflexive orders".into()));
        };
        let common::Sealed::Strict(st) = slot(sf_lit, sf_k, true, "order.strict_form")? else {
            return Err(Fail::Kernel(KernelError::new(
                ErrorCode::KindMismatch,
                "order.strict_form: takes a StrictOrder",
            )));
        };
        crate::conv_pair(p, &st)?;
    }
    if c.get("let").is_some_and(|l| !l.arr().is_empty()) {
        return Err(Fail::Unsupported("order.let (let-bound order.expect keys) not wired in this runner".into()));
    }
    let n = rel.n() as i128;
    for (k, v) in c.get("expect").map(J::obj).unwrap_or(&[]) {
        match k.as_str() {
            "R" => {
                let want = bits(v)?;
                if want != rel {
                    return Err(Fail::Mismatch(format!(
                        "order relation differs from expect.R ({})",
                        if strict { "strict" } else { "reflexive" }
                    )));
                }
            }
            "tests" => {
                let t = if strict { n + n * n * n } else { n + n * (n - 1) + n * n * n };
                if v.int() != Some(t) {
                    return Err(Fail::Mismatch(format!("{t} bit tests, expected {v:?}")));
                }
            }
            "height" => {
                let h = refl.height()?.value();
                if v.int().and_then(|x| u128::try_from(x).ok()) != Some(h) {
                    return Err(Fail::Mismatch(format!("height {h}, expected {v:?}")));
                }
            }
            other => return Err(Fail::Unsupported(format!("order.expect key '{other}' (let-bound)"))),
        }
    }
    Ok(())
}

/// v0.2 `conv_pair`: P (reflexive slot) and S (strict slot), each a literal or
/// `construct.P` / `construct.S`. Kinds of both are checked before building.
pub(super) fn m_conv_pair_v02(c: &J) -> R<()> {
    let k = c.get("construct");
    // kinds of both slots first (innermost first within each), then build
    for (x, strict) in [("P", false), ("S", true)] {
        common::precheck_slot(c.get(x), k.and_then(|k| k.get(x)), strict, &format!("conv_pair.{x}")).map_err(|e| {
            match e {
                common::SlotErr::Kernel(k) => Fail::Kernel(k),
                common::SlotErr::Unsupported(u) => Fail::Unsupported(u),
                common::SlotErr::Format(f) => Fail::Format(FormatError::new(f)),
            }
        })?;
    }
    let p = slot(c.get("P"), k.and_then(|k| k.get("P")), false, "conv_pair.P")?;
    let s = slot(c.get("S"), k.and_then(|k| k.get("S")), true, "conv_pair.S")?;
    match (p, s) {
        (common::Sealed::Order(p), common::Sealed::Strict(s)) => Ok(crate::conv_pair(&p, &s)?),
        _ => Err(Fail::Kernel(KernelError::new(ErrorCode::KindMismatch, "conv_pair needs (Order, StrictOrder)"))),
    }
}
