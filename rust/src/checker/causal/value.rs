use crate::checker::common::{self, J};
use crate::library::growth::{self, GrowState};
use crate::library::mpoly::{Poly, RatFn};
use crate::{AnyOrder, Bound, ErrorCode, Est, KernelError, Order, Order2D, Perm, Rat, Rel, StrictOrder};

pub(super) fn slot_fail(e: common::SlotErr) -> Fail {
    match e {
        common::SlotErr::Kernel(k) => Fail::K(k),
        common::SlotErr::Unsupported(u) => Fail::U(u),
        common::SlotErr::Format(f) => Fail::F(crate::FormatError::new(f)),
    }
}

#[derive(Clone)]
#[allow(clippy::large_enum_variant)] // evaluator values are short-lived; boxing would add allocations on the hot path
pub(super) enum CV {
    Q(Rat),
    B(bool),
    L(Vec<CV>),
    Rel(Rel),
    Ord(Order),
    Strict(StrictOrder),
    Perm(Perm),
    O2(Order2D),
    Est(Est<Rat>),
    EstB(Est<bool, Rat>),
    Bound(Bound<Rat>),
    Tag(&'static str),
    Sym(RatFn<Rat>),
    /// v0.2: an Undetermined comparison (never satisfies a claim; any use is
    /// `EstimateAsExact[undetermined]`).
    Undet,
}

pub(super) fn undetermined<T>() -> R<T> {
    Err(Fail::K(
        crate::Tri::Undetermined
            .holds()
            .err()
            .unwrap_or_else(|| KernelError::new(ErrorCode::EstimateAsExact(None), "undetermined")),
    ))
}

#[derive(Debug)]
pub enum Fail {
    K(KernelError),
    /// A kernel error with a growth-state counterexample.
    KS(KernelError, GrowState),
    /// A suite-format error (not a kernel code).
    F(crate::FormatError),
    U(String),
    M(String),
}

pub(super) fn state_show(s: &GrowState) -> String {
    let c: Vec<Vec<usize>> = s.pasts.iter().map(|p| growth::mask_list(*p)).collect();
    format!("{{C: {c:?}, ea: {}, eb: {}}}", s.ea, s.eb)
}

pub(super) fn state_matches(s: &GrowState, j: &J) -> bool {
    let c: Option<Vec<Vec<usize>>> = j.get("C").map(|c| {
        c.arr().iter().map(|p| p.arr().iter().filter_map(|x| x.int().map(|v| v as usize)).collect()).collect()
    });
    let mine: Vec<Vec<usize>> = s.pasts.iter().map(|p| growth::mask_list(*p)).collect();
    c.as_ref() == Some(&mine)
        && j.get("ea").and_then(J::int) == Some(s.ea as i128)
        && j.get("eb").and_then(J::int) == Some(s.eb as i128)
}

impl From<KernelError> for Fail {
    fn from(e: KernelError) -> Fail {
        Fail::K(e)
    }
}

pub type R<T> = Result<T, Fail>;

pub(super) fn m<T>(s: impl Into<String>) -> R<T> {
    Err(Fail::M(s.into()))
}

thread_local! {
    /// Entries checked through the documented legacy `live` mapping.
    static LEGACY_LIVE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(super) fn ferr<T>(s: impl Into<String>) -> R<T> {
    Err(Fail::F(crate::FormatError::new(s)))
}

pub(super) fn kerr<T>(c: ErrorCode, s: impl Into<String>) -> R<T> {
    Err(Fail::K(KernelError::new(c, s)))
}

pub(super) fn show(v: &CV) -> String {
    match v {
        CV::Q(r) => r.to_string(),
        CV::B(b) => b.to_string(),
        CV::L(xs) => format!("[{}]", xs.iter().map(show).collect::<Vec<_>>().join(", ")),
        CV::Rel(_) => "Rel".into(),
        CV::Ord(o) => format!("Order[{}]", o.n()),
        CV::Strict(_) => "StrictOrder".into(),
        CV::Perm(p) => format!("perm{:?}", p.as_slice()),
        CV::O2(_) => "Order2D".into(),
        CV::Est(e) => format!("Est{{{}, n={}, rule={}}}", e.declassify_for_report(), e.n().value(), e.rule()),
        CV::EstB(e) => format!("Est[Bool]{{{}, n={}}}", e.declassify_for_report(), e.n().value()),
        CV::Bound(_) => "Bound".into(),
        CV::Tag(t) => (*t).into(),
        CV::Sym(s) => s.to_string(),
        CV::Undet => "Undetermined".into(),
    }
}

pub(super) fn q(i: i128) -> CV {
    CV::Q(Rat::from_int(i))
}

pub(super) fn rat_of(v: &CV) -> R<Rat> {
    match v {
        CV::Q(r) => Ok(*r),
        CV::Est(_) | CV::EstB(_) => kerr(ErrorCode::EstimateAsExact(None), "an Est used as an exact value"),
        CV::Undet => undetermined(),
        o => m(format!("expected a number, got {}", show(o))),
    }
}

pub(super) fn int_of(v: &CV) -> R<i128> {
    let r = rat_of(v)?;
    if !r.is_integer() {
        return kerr(ErrorCode::NotInGrain, format!("{r} is not an integer"));
    }
    r.num_i128().ok_or_else(|| Fail::K(KernelError::new(ErrorCode::Overflow, "int_of > i128")))
}

pub(super) fn nat_of(v: &CV) -> R<usize> {
    usize::try_from(int_of(v)?).map_err(|_| Fail::K(KernelError::new(ErrorCode::NotInGrain, "expected a natural")))
}

pub(super) fn list_of(v: &CV) -> R<&[CV]> {
    match v {
        CV::L(xs) => Ok(xs),
        o => m(format!("expected a list, got {}", show(o))),
    }
}

pub(super) fn nats(v: &CV) -> R<Vec<usize>> {
    list_of(v)?.iter().map(nat_of).collect()
}

pub(super) fn ints(v: &CV) -> R<Vec<i128>> {
    list_of(v)?.iter().map(int_of).collect()
}

pub(super) fn pairs_of(v: &CV) -> R<Vec<(usize, usize)>> {
    list_of(v)?
        .iter()
        .map(|p| {
            let x = nats(p)?;
            if x.len() != 2 {
                return m("pair expected");
            }
            Ok((x[0], x[1]))
        })
        .collect()
}

pub(super) fn nat_list(xs: &[usize]) -> CV {
    CV::L(xs.iter().map(|&x| q(x as i128)).collect())
}

pub(super) fn pair_list(xs: &[(usize, usize)]) -> CV {
    CV::L(xs.iter().map(|&(a, b)| nat_list(&[a, b])).collect())
}

/// The order-kinds rule (spec §7): only a certified reflexive `Order` is accepted.
pub(super) fn need_order(v: &CV) -> R<&Order> {
    match v {
        CV::Ord(o) => Ok(o),
        CV::Strict(s) => Err(AnyOrder::Strict(s.clone())
            .require_order()
            .err()
            .map(Fail::K)
            .unwrap_or(Fail::M("strict accepted".into()))),
        CV::Rel(r) => Err(AnyOrder::Uncertified(r.clone())
            .require_order()
            .err()
            .map(Fail::K)
            .unwrap_or(Fail::M("rel accepted".into()))),
        o => kerr(ErrorCode::UncertifiedOrder, format!("{} is not an Order", show(o))),
    }
}

pub(super) fn rel_of(v: &CV) -> R<Rel> {
    match v {
        CV::Rel(r) => Ok(r.clone()),
        CV::Ord(o) => Ok(o.relation().clone()),
        CV::Strict(s) => Ok(s.relation().clone()),
        o => m(format!("expected a relation, got {}", show(o))),
    }
}

pub(super) fn perm_of(v: &CV) -> R<Perm> {
    match v {
        CV::Perm(p) => Ok(p.clone()),
        o => m(format!("expected a perm, got {}", show(o))),
    }
}

pub(super) fn sym_of(v: &CV) -> R<RatFn<Rat>> {
    match v {
        CV::Sym(s) => Ok(s.clone()),
        CV::Q(r) => Ok(RatFn::poly(Poly::constant(*r))?),
        CV::Est(_) | CV::EstB(_) => kerr(ErrorCode::EstimateAsExact(None), "an Est in an identity"),
        o => m(format!("expected a polynomial, got {}", show(o))),
    }
}

pub(super) fn intern_tag(s: &str) -> &'static str {
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};
    static POOL: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();
    let mut set = POOL.get_or_init(|| Mutex::new(HashSet::new())).lock().unwrap();
    if let Some(&existing) = set.get(s) {
        return existing;
    }
    let leaked: &'static str = Box::leak(s.to_string().into_boxed_str());
    set.insert(leaked);
    leaked
}
