use super::closed_objects::{is_float, only, HOLDS_REGISTRY};
use super::construct::CONSTRUCT_RULES;
use super::expr::{parse_expr, E};
use super::json::J;
use super::spec::{spec_v02, spec_v02_shapes};

/// Spec §4.1 METHOD names.
pub const METHODS: [&str; 11] =
    ["compute", "identity", "sos", "sos_multi", "grid", "process", "order", "conv_pair", "reject", "all", "mset"];

/// Envelope `kind` values (v0.2, closed).
pub const KINDS: [&str; 6] = ["exact", "identity", "inequality", "process", "rejection", "estimate"];

fn name_ok(n: &str) -> Result<(), String> {
    let mut cs = n.chars();
    let lexical =
        cs.next().is_some_and(|c| c.is_ascii_alphabetic()) && cs.all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !lexical {
        return Err(format!("name '{n}' must match [A-Za-z][A-Za-z0-9_]* (v0.2)"));
    }
    if n == "R_prev" || HOLDS_REGISTRY.contains(&n) || METHODS.contains(&n) {
        return Err(format!("name '{n}' is reserved and cannot be bound (v0.2)"));
    }
    Ok(())
}

pub(crate) fn no_floats(j: &J, at: &str) -> Result<(), String> {
    match j {
        J::Num(n) if is_float(n) => Err(format!("JSON float {n} at {at} (v0.2: floats are format errors everywhere)")),
        J::Arr(xs) => xs.iter().try_for_each(|x| no_floats(x, at)),
        J::Obj(kv) => kv.iter().try_for_each(|(k, v)| no_floats(v, k)),
        _ => Ok(()),
    }
}

/// v0.2 claim rules: closed `certificate` per method, bound names, required
/// `expect_detail` for CertificateInvalid, and no JSON floats.
pub(super) fn v02_claim(c: &J) -> Result<(), String> {
    let m = c.get("method").map_or("", J::str);
    no_floats(c, m)?;
    if m == "compute" && c.get("expect").is_none() && c.get("expect_exact").is_none() && c.get("expect_est").is_none() {
        return Err(
            "compute (v0.2) requires at least one expectation ('expect', 'expect_exact', or 'expect_est')".into()
        );
    }
    if let Some(cert) = c.get("certificate") {
        let allowed: &[&str] = match m {
            "identity" | "compute" => &["factorization"],
            // "" = a sos_multi block (blocks carry no method)
            "sos" | "" => {
                &["multiplier", "multiplier_sos", "squares", "constraints", "uses_hypotheses", "factorization"]
            }
            "process" => &["inductive", "pre_multipliers", "exhaustive"],
            _ => &[],
        };
        only(cert, allowed, &format!("{m}.certificate (v0.2)"))?;
    }
    // binders
    for l in c.get("let").map(J::arr).unwrap_or(&[]) {
        name_ok(l.arr().first().map_or("", J::str))?;
    }
    for k in ["vars", "state", "params"] {
        for v in c.get(k).map(J::arr).unwrap_or(&[]) {
            name_ok(v.str())?;
        }
    }
    if let Some(J::Arr(xs)) = c.get("input") {
        xs.iter().try_for_each(|v| name_ok(v.str()))?;
    }
    for d in c.get("defs").map(J::arr).unwrap_or(&[]) {
        name_ok(d.get("name").map_or("", J::str))?;
        for p in d.get("params").map(J::arr).unwrap_or(&[]) {
            name_ok(p.str())?;
        }
    }
    for (k, sj) in c.get("series").map(J::obj).unwrap_or(&[]) {
        name_ok(k)?;
        for i in sj.get("indices").map(J::arr).unwrap_or(&[]) {
            name_ok(i.str())?;
        }
    }
    if m == "compute" {
        for (k, _) in c.get("inputs").map(J::obj).unwrap_or(&[]) {
            name_ok(k)?;
        }
    }
    if m == "reject"
        && c.get("expect_error").map(J::str) == Some("CertificateInvalid")
        && !matches!(c.get("expect_detail"), Some(J::Str(s)) if !s.is_empty())
    {
        return Err("'expect_detail' is a required property for CertificateInvalid (v0.2)".into());
    }
    if spec_v02_shapes() {
        no_ge_gt(c, m)?;
        v02_shapes(c, m)?;
    }
    Ok(())
}

/// Keys whose string values are free text, never expressions.
const FREE_TEXT_KEYS: [&str; 5] = ["expect_detail", "expect_format_error", "note", "notes", "title"];

/// Does `src` call `name(` (identifier boundary on the left, optional spaces)?
fn calls(src: &str, name: &str) -> bool {
    let b = src.as_bytes();
    src.match_indices(name).any(|(i, _)| {
        let left_ok = i == 0 || b.get(i - 1).is_none_or(|c| !(c.is_ascii_alphanumeric() || *c == b'_'));
        let rest = src.get(i + name.len()..).unwrap_or("").trim_start();
        left_ok && rest.starts_with('(')
    })
}

/// The v0.2 comparison builtins (ADDENDUM A2; spec-owner ruling).
pub const COMPARISONS: [&str; 3] = ["le", "lt", "eq"];

/// One call `f(args…)` against the v0.2 comparison rules (A2, A4.3, A4.4).
fn call_rule(f: &str, argc: Option<usize>) -> Result<(), String> {
    match f {
        "ge" | "gt" => Err(format!("{f} is not a v0.2 built-in (comparisons are le, lt, eq; the migrator swaps the arguments)")),
        "est_le" => Err("est_le is retired in v0.2 (no alias; the migrator rewrites it to le)".into()),
        _ if COMPARISONS.contains(&f) => match argc {
            Some(n) if n != 2 => Err(format!("{f} takes two arguments, got {n} (v0.2 A4.4: arity is a format error)")),
            _ => Ok(()),
        },
        // A4.3: a half-width written in a claim is not a certificate; estimator(name, r) only
        "estimator" => match argc {
            Some(n) if n != 2 => Err(format!("estimator takes (name, r), got {n} arguments (v0.2 A4.3: a bound written in a claim is not a certificate)")),
            _ => Ok(()),
        },
        _ => Ok(()),
    }
}

fn expr_calls(e: &E, out: &mut Vec<(String, usize)>) {
    match e {
        E::Call(f, args) => {
            out.push((f.clone(), args.len()));
            args.iter().for_each(|a| expr_calls(a, out));
        }
        E::Neg(x) | E::Index(x, _) => expr_calls(x, out),
        E::Bin(_, a, b) => {
            expr_calls(a, out);
            expr_calls(b, out);
        }
        E::List(xs) => xs.iter().for_each(|a| expr_calls(a, out)),
        E::Int(_) | E::Name(_) => {}
    }
}

/// The v0.2 comparison rules on one string: parsed when it is an expression
/// (arity checked); otherwise a lexical scan for the banned names.
pub fn comparison_rules(src: &str) -> Result<(), String> {
    match parse_expr(src) {
        Ok(e) => {
            let mut cs = Vec::new();
            expr_calls(&e, &mut cs);
            cs.iter().try_for_each(|(f, n)| call_rule(f, Some(*n)))
        }
        Err(_) => ["ge", "gt", "est_le"].into_iter().filter(|f| calls(src, f)).try_for_each(|f| call_rule(f, None)),
    }
}

/// Spec-owner ruling (GRANUM_SPEC=0.2): the comparison builtins are exactly `le`,
/// `lt`, `eq`, each with two arguments; `ge`/`gt`/`est_le` and a wrong arity are
/// format errors, raised before anything is evaluated.
fn no_ge_gt(j: &J, at: &str) -> Result<(), String> {
    match j {
        J::Str(s) => comparison_rules(s).map_err(|e| format!("{e} at {at}: {s:?}")),
        J::Arr(xs) => xs.iter().try_for_each(|x| no_ge_gt(x, at)),
        J::Obj(kv) => {
            kv.iter().filter(|(k, _)| !FREE_TEXT_KEYS.contains(&k.as_str())).try_for_each(|(k, v)| no_ge_gt(v, k))
        }
        _ => Ok(()),
    }
}

/// Reserved slot names of a claim form (ruling: only within their own form).
fn slot_names(m: &str) -> &'static [&'static str] {
    match m {
        "order" => &["R"],
        "conv_pair" => &["P", "S"],
        _ => &[],
    }
}

/// `order.expect` keys with fixed meanings.
pub const ORDER_EXPECT_RESERVED: [&str; 3] = ["R", "tests", "height"];

fn construct_expr(k: &J, at: &str) -> Result<(), String> {
    let J::Obj(kv) = k else {
        return Err(format!("{at} must be an object {{perm2d | rule | to_reflexive | to_strict}}"));
    };
    let [(key, v)] = kv.as_slice() else {
        return Err(format!("{at} must have exactly one of perm2d | rule | to_reflexive | to_strict"));
    };
    match key.as_str() {
        "perm2d" => match v {
            J::Arr(ps)
                if ps.len() == 2
                    && ps.iter().all(|p| matches!(p, J::Arr(xs) if xs.iter().all(|x| x.int().is_some()))) =>
            {
                Ok(())
            }
            _ => Err(format!("{at}.perm2d must be [sigma, tau] (two integer lists)")),
        },
        "rule" => {
            // Registry {name: rel | refl_rel | refl_closure, n, pairs}
            only(v, &["name", "n", "pairs"], &format!("{at}.rule"))?;
            let name = v.get("name").map_or("", J::str);
            if !CONSTRUCT_RULES.contains(&name) {
                return Err(format!("{at}.rule: unknown rule '{name}' (registry {CONSTRUCT_RULES:?})"));
            }
            if v.get("n").and_then(J::int).is_none_or(|n| n < 0) || !matches!(v.get("pairs"), Some(J::Arr(_))) {
                return Err(format!("{at}.rule needs n (int >= 0) and pairs (list)"));
            }
            Ok(())
        }
        "to_reflexive" | "to_strict" => construct_expr(v, &format!("{at}.{key}")),
        other => Err(format!("{at}: unknown constructor '{other}'")),
    }
}

/// Final v0.2 shape rulings (GRANUM_SPEC=0.2 only).
fn v02_shapes(c: &J, m: &str) -> Result<(), String> {
    if let Some(inv) = c.get("invariant") {
        let J::Arr(items) = inv else { return Err("invariant is not of type 'array' (v0.2: always a list)".into()) };
        for it in items {
            if !matches!(it, J::Obj(_)) {
                return Err(format!(
                    "invariant item must be an inline object {{predicate, name?, over?}} (v0.2), got {it:?}"
                ));
            }
        }
    }
    if let Some(st) = c.get("step") {
        if let J::Obj(_) = st {
            if st.get("map").is_some() {
                only(st, &["map"], "step {map}")?;
            }
        }
    }
    let slots = slot_names(m);
    for l in c.get("let").map(J::arr).unwrap_or(&[]) {
        let n = l.arr().first().map_or("", J::str);
        if slots.contains(&n) {
            return Err(format!("'{n}' is a reserved slot of {m} and cannot be bound in let (v0.2)"));
        }
    }
    match m {
        "order" => {
            match (c.get("R").is_some(), c.get("construct")) {
                (true, Some(_)) => return Err("order: exactly one of R | construct (both given) (v0.2)".into()),
                (false, None) => return Err("order: 'construct' is a required property when R is absent (v0.2)".into()),
                (false, Some(k)) => construct_expr(k, "order.construct")?,
                (true, None) => {}
            }
            if c.get("perm2d").is_some() {
                return Err("order.perm2d moved to construct.perm2d (v0.2)".into());
            }
            if let Some(sf @ J::Obj(_)) = c.get("strict_form") {
                only(sf, &["construct"], "order.strict_form")?;
                construct_expr(
                    sf.get("construct").ok_or("order.strict_form needs construct")?,
                    "order.strict_form.construct",
                )?;
            }
            let bound: Vec<&str> =
                c.get("let").map(J::arr).unwrap_or(&[]).iter().map(|l| l.arr().first().map_or("", J::str)).collect();
            for (k, _) in c.get("expect").map(J::obj).unwrap_or(&[]) {
                if !ORDER_EXPECT_RESERVED.contains(&k.as_str()) && !bound.contains(&k.as_str()) {
                    return Err(format!("order.expect: '{k}' is neither a reserved key {ORDER_EXPECT_RESERVED:?} nor bound in order.let (v0.2)"));
                }
            }
        }
        "conv_pair" => {
            let k = c.get("construct");
            if let Some(k) = k {
                only(k, &["P", "S"], "conv_pair.construct")?;
            }
            for x in ["P", "S"] {
                match (c.get(x).is_some(), k.and_then(|k| k.get(x))) {
                    (true, Some(_)) => {
                        return Err(format!("conv_pair: exactly one of {x} | construct.{x} (both given) (v0.2)"))
                    }
                    (false, None) => {
                        return Err(format!("conv_pair: '{x}' is a required property (or construct.{x}) (v0.2)"))
                    }
                    (false, Some(e)) => construct_expr(e, &format!("conv_pair.construct.{x}"))?,
                    (true, None) => {}
                }
            }
        }
        _ => {}
    }
    Ok(())
}

/// v0.2 envelope rules for a suite entry: `kind` required, closed list, and
/// `rejection` ⇒ `check.method = reject`. Other metadata stays non-semantic.
#[allow(dead_code)]
pub fn v02_envelope(e: &J) -> Result<(), String> {
    if !spec_v02() {
        return Ok(());
    }
    no_floats(e, "entry")?;
    let kind = e.get("kind").ok_or("'kind' is a required property of an entry (v0.2)")?.str();
    if !KINDS.contains(&kind) {
        return Err(format!("unknown entry kind '{kind}' (v0.2)"));
    }
    if kind == "rejection" && e.get("check").and_then(|c| c.get("method")).map(J::str) != Some("reject") {
        return Err("kind 'rejection' requires check.method = reject (v0.2)".into());
    }
    if spec_v02_shapes() {
        source_objects(e.get("source"))?;
    }
    Ok(())
}

/// v0.2: `source` is a list of `{ref, where}` objects, not pairs.
#[allow(dead_code)]
pub fn source_objects(src: Option<&J>) -> Result<(), String> {
    for s in src.map(J::arr).unwrap_or(&[]) {
        if !matches!(s, J::Obj(_)) {
            return Err("source items must be {ref, where} objects, not pairs (v0.2)".into());
        }
        only(s, &["ref", "where"], "source item")?;
    }
    Ok(())
}

// ----------------------------------------------------------------------------- v0.2 construct kinds
