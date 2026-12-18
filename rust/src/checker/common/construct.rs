use super::error_paths::a1_parse;
use super::json::J;

/// `construct.rule` registry (CAUSAL_NOTES `construct_rule`): each builds an
/// unsealed Rel `{name, n, pairs}`; the slot's certificate seals it.
pub const CONSTRUCT_RULES: [&str; 3] = ["rel", "refl_rel", "refl_closure"];

/// Kind produced by a construct layer.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CKind {
    /// unsealed relation (rule): fits any slot, sealed there
    Rel,
    /// reflexive partial order
    Order,
    /// strict partial order
    Strict,
}

/// Why a construct's kind check did not produce a kind.
#[allow(dead_code)]
#[derive(Debug)]
pub enum ConstructErr {
    /// KindMismatch, detail names the failing layer (path).
    Kind(crate::KernelError),
    /// a rule outside the registry (normally refused earlier by the format check).
    Rule,
}

fn kind_name(k: CKind) -> &'static str {
    match k {
        CKind::Rel => "a Rel",
        CKind::Order => "an Order",
        CKind::Strict => "a StrictOrder",
    }
}

fn kind_mismatch(path: &str, want: CKind, got: CKind) -> ConstructErr {
    ConstructErr::Kind(crate::KernelError::new(
        crate::ErrorCode::KindMismatch,
        format!("{path}: takes {}, got {}", kind_name(want), kind_name(got)),
    ))
}

/// Kind of a construct expression, checked at every layer, innermost first:
/// perm2d builds a StrictOrder, a rule an unsealed Rel, `to_strict` takes an
/// Order, `to_reflexive` takes a StrictOrder (a Rel is neither). `path` names
/// this layer (e.g. `construct`); an argument is `<path>.<ctor>.arg`.
#[allow(dead_code)]
pub fn construct_kind(k: &J, path: &str) -> Result<CKind, ConstructErr> {
    if k.get("perm2d").is_some() {
        return Ok(CKind::Strict);
    }
    if let Some(r) = k.get("rule") {
        return if CONSTRUCT_RULES.contains(&r.get("name").map_or("", J::str)) {
            Ok(CKind::Rel)
        } else {
            Err(ConstructErr::Rule)
        };
    }
    for (ctor, takes, gives) in
        [("to_strict", CKind::Order, CKind::Strict), ("to_reflexive", CKind::Strict, CKind::Order)]
    {
        if let Some(x) = k.get(ctor) {
            let arg = format!("{path}.{ctor}.arg");
            let got = construct_kind(x, &arg)?;
            if got != takes {
                return Err(kind_mismatch(&arg, takes, got));
            }
            return Ok(gives);
        }
    }
    Err(ConstructErr::Rule)
}

/// Slot check (after the construct's own layers): a construct in a slot of kind
/// `strict` must produce that kind, or an unsealed Rel (sealed by the slot).
#[allow(dead_code)]
pub fn slot_kind(k: &J, path: &str, slot: &str, strict: bool) -> Result<(), ConstructErr> {
    let want = if strict { CKind::Strict } else { CKind::Order };
    let got = construct_kind(k, path)?;
    if got != want && got != CKind::Rel {
        return Err(kind_mismatch(slot, want, got));
    }
    Ok(())
}

/// A built construct value.
#[allow(dead_code)]
pub enum Built {
    /// unsealed relation
    Rel(crate::Rel),
    /// reflexive order
    Order(crate::Order),
    /// strict order
    Strict(crate::StrictOrder),
}

fn kind_err(m: &str) -> crate::KernelError {
    crate::KernelError::new(crate::ErrorCode::KindMismatch, m.to_string())
}

/// Prefix a KindMismatch raised at `path` with its A1 path (`<path>: <text>`),
/// unless an inner layer already located it. (A4.6, corrected: in v0.2 only
/// KindMismatch carries a path.)
fn located(path: &str, mut e: crate::KernelError) -> crate::KernelError {
    if a1_parse(&e.detail).is_none() {
        e.detail = format!("{path}: {}", e.detail);
    }
    e
}

/// The A1 root of a slot's construct layers, as A1 and the schema's
/// `constructor_layer` pattern write them: `order.R` → `construct`,
/// `conv_pair.P` → `construct.P`, `conv_pair.S` → `construct.S`,
/// `order.strict_form` → `strict_form.construct`.
#[allow(dead_code)]
pub fn construct_root(slot: &str) -> String {
    match slot.split_once('.') {
        Some(("conv_pair", x)) => format!("construct.{x}"),
        Some(("order", "strict_form")) => "strict_form.construct".into(),
        _ => "construct".into(),
    }
}

/// Build a construct (kinds already checked by [`construct_kind`]). `path` is
/// this layer's A1 path (e.g. `construct`, `construct.P`, `strict_form.construct`).
/// Only a KindMismatch carries a path (`<path>.to_strict.arg…`); other errors
/// (CertificateInvalid[perm], …) keep the bare spec 4.2 tag and their text (A4.6).
#[allow(dead_code)]
pub fn construct_build(k: &J, path: &str) -> crate::KResult<Built> {
    use crate::{Order2D, Perm, Rel};
    let ints = |j: &J| -> Vec<usize> {
        j.arr().iter().map(|x| x.int().and_then(|v| usize::try_from(v).ok()).unwrap_or(usize::MAX)).collect()
    };
    if let Some(pp) = k.get("perm2d") {
        let v: Vec<Vec<usize>> = pp.arr().iter().map(ints).collect();
        let (s, t) = (v.first().cloned().unwrap_or_default(), v.get(1).cloned().unwrap_or_default());
        return Ok(Built::Strict(Order2D::new(Perm::new(s)?, Perm::new(t)?)?.to_order()?.to_strict()));
    }
    if let Some(r) = k.get("rule") {
        let name = r.get("name").map_or("", J::str);
        let n = r.get("n").and_then(J::int).and_then(|v| usize::try_from(v).ok()).unwrap_or(0);
        // Registry rules are unkinded: a raw Rel[n], sealed by the outer layer's certificate
        let mut rel = if name == "rel" { Rel::empty(n) } else { Rel::identity(n) };
        for p in r.get("pairs").map(J::arr).unwrap_or(&[]) {
            let xy = ints(p);
            rel.insert(xy.first().copied().unwrap_or(usize::MAX), xy.get(1).copied().unwrap_or(usize::MAX))?;
        }
        return Ok(Built::Rel(if name == "refl_closure" { rel.closure() } else { rel }));
    }
    if let Some(x) = k.get("to_strict") {
        let arg = format!("{path}.to_strict.arg");
        return match construct_build(x, &arg)? {
            Built::Order(o) => Ok(Built::Strict(o.to_strict())),
            _ => Err(located(&arg, kind_err("to_strict takes an Order"))),
        };
    }
    if let Some(x) = k.get("to_reflexive") {
        let arg = format!("{path}.to_reflexive.arg");
        return match construct_build(x, &arg)? {
            Built::Strict(s) => Ok(Built::Order(s.to_reflexive())),
            _ => Err(located(&arg, kind_err("to_reflexive takes a StrictOrder"))),
        };
    }
    Err(located(path, kind_err("unknown constructor")))
}

/// A sealed slot value.
#[allow(dead_code)]
pub enum Sealed {
    /// reflexive slot
    Order(crate::Order),
    /// strict slot
    Strict(crate::StrictOrder),
}

fn bit_matrix(m: &J) -> Result<crate::Rel, SlotErr> {
    let J::Arr(rows) = m else {
        return Err(SlotErr::Format("relation matrix must be a 2D array of 0/1 integers".into()));
    };
    let mut mat = Vec::with_capacity(rows.len());
    for r in rows {
        let J::Arr(cells) = r else {
            return Err(SlotErr::Format("relation matrix row must be an array of 0/1 integers".into()));
        };
        let mut row = Vec::with_capacity(cells.len());
        for x in cells {
            match x.int() {
                Some(0) => row.push(false),
                Some(1) => row.push(true),
                _ => return Err(SlotErr::Format(format!("relation matrix cell must be 0 or 1, got {x:?}"))),
            }
        }
        mat.push(row);
    }
    Ok(crate::Rel::from_matrix(&mat)?)
}

/// Fill a v0.2 slot (`slot` = its A1 path, e.g. `order.R`) from its literal bit
/// matrix or its construct (exactly one, already format-checked): kinds
/// innermost first, then the slot, then build; a Rel (literal or rule) is
/// sealed by the slot's certificate (POCert/SPOCert). The construct's layers
/// are rooted at [`construct_root`]; a kind failure of the outermost result
/// names the slot. Certificate failures carry no path (A4.6).
#[allow(dead_code)]
pub fn fill_slot(lit: Option<&J>, k: Option<&J>, strict: bool, slot: &str) -> Result<Sealed, SlotErr> {
    precheck_slot(lit, k, strict, slot)?;
    let rel = match (lit, k) {
        (Some(m), _) => bit_matrix(m)?,
        (None, Some(k)) => match construct_build(k, &construct_root(slot))? {
            Built::Rel(r) => r,
            Built::Order(o) => return Ok(Sealed::Order(o)),
            Built::Strict(s) => return Ok(Sealed::Strict(s)),
        },
        (None, None) => return Err(SlotErr::Format(format!("'{slot}' or construct is required"))),
    };
    Ok(if strict {
        Sealed::Strict(crate::StrictOrder::strict_order(rel)?)
    } else {
        Sealed::Order(crate::Order::order(rel)?)
    })
}

/// Kind check of one slot only (no building), so a claim can check the kinds of
/// all its slots before any certificate runs.
#[allow(dead_code)]
pub fn precheck_slot(lit: Option<&J>, k: Option<&J>, strict: bool, slot: &str) -> Result<(), SlotErr> {
    if let (None, Some(k)) = (lit, k) {
        slot_kind(k, &construct_root(slot), slot, strict).map_err(|e| match e {
            ConstructErr::Kind(e) => SlotErr::Kernel(e),
            ConstructErr::Rule => SlotErr::Unsupported("construct.rule outside the registry".into()),
        })?;
    }
    Ok(())
}

/// Errors from [`fill_slot`].
#[allow(dead_code)]
#[derive(Debug)]
pub enum SlotErr {
    /// a kernel error (KindMismatch, CertificateInvalid, ...)
    Kernel(crate::KernelError),
    /// not implemented
    Unsupported(String),
    /// malformed
    Format(String),
}

impl From<crate::KernelError> for SlotErr {
    fn from(e: crate::KernelError) -> Self {
        SlotErr::Kernel(e)
    }
}
