use super::claim_rules::v02_claim;
use super::json::J;
use super::spec::{spec_v02, spec_v02_shapes};

/// v0.1.1 §4.1 closed schema: an unknown field in one of the fully defined
/// objects is a format error. All other objects (and entry metadata) are open.
#[allow(dead_code)]
pub fn closed_objects(c: &J) -> Result<(), String> {
    if spec_v02_shapes() && c.get("method").map(J::str) == Some("compute") {
        const COMPUTE_KEYS: &[&str] = &[
            "method",
            "inputs",
            "let",
            "expect",
            "expect_est",
            "expect_exact",
            "domain",
            "types",
            "defs",
            "nonzero",
            "certificate",
            "inverse_witness",
            "decimal",
            "tags",
        ];
        for (k, _) in c.obj() {
            if !COMPUTE_KEYS.contains(&k.as_str()) {
                return Err(format!("unknown key '{k}' on compute check (v0.2)"));
            }
        }
        if let Some(ex) = c.get("expect") {
            if !matches!(ex, J::Obj(_)) {
                return Err("compute.expect must be an object (v0.2)".into());
            }
        }
    }
    if let Some(inv) = c.get("invariant") {
        closed_invariant(inv)?;
    }
    if let Some(is) = c.get("input_set") {
        // §4.1 defines only the object form {ranges, where_zero}
        only(is, &["ranges", "where_zero"], "input_set")?;
        exprs_list(is.get("where_zero"), "input_set.where_zero")?;
    }
    let closed_process = c.get("input").is_none() && c.get("input_set").is_none();
    if let Some(lv) = c.get("live") {
        only(
            lv,
            &["within", "zero", "predicate", "starts", "inputs", "states_k_max", "domain", "expect_starts"],
            "live",
        )?;
        match (lv.get("zero"), lv.get("predicate")) {
            (Some(_), Some(_)) | (None, None) => return Err("live needs exactly one of zero | predicate".into()),
            (Some(z), None) => exprs_list(Some(z), "live.zero")?,
            (None, Some(p)) => {
                closed_predicate(p)?;
                if mentions_r_prev(p) {
                    return Err("live.predicate is one-state: R_prev is not available".into());
                }
            }
        }
        match lv.get("starts") {
            None => return Err("live.starts is required".into()),
            Some(J::Str(s)) if s == "reachable" => {
                if lv.get("states_k_max").is_none() {
                    return Err("starts = 'reachable' requires states_k_max".into());
                }
            }
            Some(s @ J::Obj(_)) => {
                only(s, &["ranges", "where_zero"], "live.starts")?;
                exprs_list(s.get("where_zero"), "live.starts.where_zero")?;
            }
            Some(_) => return Err("live.starts must be {ranges, where_zero} or 'reachable'".into()),
        }
        match lv.get("inputs") {
            None if closed_process => {}
            Some(_) if closed_process => {
                return Err("a closed process (no input) has one input sequence and omits 'inputs'".into())
            }
            None => return Err("live: 'inputs' is required for a process with inputs".into()),
            Some(J::Str(s)) if s == "all" || s == "exists" => {
                // a finite input set per state: input_set, or input "stem" | "selection"
                let enumerated = matches!(c.get("input"), Some(J::Str(k)) if k == "stem" || k == "selection");
                if c.get("input_set").is_none() && !enumerated {
                    return Err(format!("live: inputs = '{s}' needs a declared finite input set (input_set, or input 'stem' | 'selection')"));
                }
            }
            Some(J::Str(s)) => return Err(format!("live: inputs = '{s}' is not allowed (all | exists | {{policy}})")),
            Some(p @ J::Obj(_)) => {
                only(p, &["policy"], "live.inputs")?;
                let name = p.get("policy").map_or("", J::str);
                if !POLICIES.contains(&name) {
                    return Err(format!("unknown input policy '{name}'"));
                }
            }
            Some(_) => return Err("live.inputs must be 'all', 'exists' or {policy}".into()),
        }
    }
    if let Some(cert) = c.get("certificate") {
        if let Some(ex) = cert.get("exhaustive") {
            if !matches!(ex, J::Obj(_)) {
                return Err("exhaustive must be an object".into());
            }
            if ex.get("states_k_max").is_some() {
                only(ex, &["states_k_max", "expect"], "certificate.exhaustive")?;
                if let Some(e) = ex.get("expect") {
                    only(e, &["states", "pairs", "widen"], "exhaustive.expect")?;
                }
            } else {
                only(ex, &["domain", "ranges", "expect"], "certificate.exhaustive")?;
                if let Some(e) = ex.get("expect") {
                    only(e, &["states", "satisfying"], "exhaustive.expect")?;
                }
            }
        }
        if let Some(fz) = cert.get("factorization") {
            let J::Arr(items) = fz else { return Err("certificate.factorization must be a list".into()) };
            for f in items {
                only(f, &["of", "c", "factors"], "certificate.factorization item")?;
                if !matches!(f.get("of"), Some(J::Str(_))) {
                    return Err("factorization item needs 'of' (an expression string)".into());
                }
                exprs_list(f.get("factors"), "factorization.factors")?;
                if f.get("factors").is_none() {
                    return Err("factorization item needs 'factors'".into());
                }
                match f.get("c") {
                    // Items are closed with integer entries, so a float is a format error (both modes)
                    Some(k) if !int_or_ratio(k) => {
                        return Err(format!("factorization.c must be an integer or \"p/q\", got {k:?}"))
                    }
                    None if spec_v02() => return Err("factorization item needs 'c' (v0.2)".into()),
                    _ => {}
                }
            }
        }
        if let Some(u) = cert.get("uses_hypotheses") {
            if !matches!(u, J::Arr(xs) if xs.iter().all(|x| matches!(x, J::Str(_)))) {
                return Err("certificate.uses_hypotheses must be a list of strings".into());
            }
        }
    }
    exprs_list(c.get("assumptions_nonneg"), "assumptions_nonneg")?;
    if spec_v02() {
        v02_claim(c)?;
    }
    if let Some(x) = c.get("inner") {
        closed_objects(x)?;
    }
    for k in ["checks", "blocks"] {
        for x in c.get(k).map(J::arr).unwrap_or(&[]) {
            closed_objects(x)?;
        }
    }
    Ok(())
}

// ----------------------------------------------------------------------------- v0.2-only rules

/// Is this JSON number a float (has a fraction or exponent)?
pub(super) fn is_float(n: &str) -> bool {
    n.contains(['.', 'e', 'E'])
}

/// An integer, or a rational string "p/q" / "n" with integer parts (no floats).
pub(super) fn int_or_ratio(j: &J) -> bool {
    match j {
        J::Num(n) => !is_float(n),
        J::Str(s) => {
            let ok = |t: &str| {
                let t = t.trim();
                let t = t.strip_prefix('-').unwrap_or(t);
                !t.is_empty() && t.chars().all(|c| c.is_ascii_digit())
            };
            match s.split_once('/') {
                Some((a, b)) => ok(a) && ok(b),
                None => ok(s),
            }
        }
        _ => false,
    }
}

pub(super) fn exprs_list(j: Option<&J>, what: &str) -> Result<(), String> {
    match j {
        None => Ok(()),
        Some(J::Arr(xs)) if xs.iter().all(|x| matches!(x, J::Str(_))) => Ok(()),
        Some(_) => Err(format!("{what} must be a list of expression strings")),
    }
}

pub(super) fn only(obj: &J, allowed: &[&str], what: &str) -> Result<(), String> {
    let J::Obj(kv) = obj else { return Err(format!("{what} must be an object")) };
    let mut bad: Vec<&str> = kv.iter().map(|(k, _)| k.as_str()).filter(|k| !allowed.contains(k)).collect();
    bad.sort_unstable();
    let bad: Vec<String> = bad.iter().map(|k| format!("'{k}'")).collect();
    if bad.is_empty() {
        Ok(())
    } else {
        Err(format!("field(s) [{}] not defined in {what}", bad.join(", ")))
    }
}

/// The closed `holds` registry (§4.1, v0.1.1).
pub const HOLDS_REGISTRY: [&str; 5] =
    ["rel_is_order", "top_maximal", "pasts_unchanged", "natural_rel", "newborn_is_post"];

/// The closed input-policy registry (§4.1, v0.1.1).
pub const POLICIES: [&str; 1] = ["gregarious_mod3"];

/// The spec's argument list for each registry predicate (§4.1 table).
fn holds_args(name: &str) -> &'static [&'static str] {
    if name == "pasts_unchanged" {
        &["R_prev", "R"]
    } else {
        &["R"]
    }
}

/// Does this predicate (or expression list) mention `R_prev`?
pub(super) fn mentions_r_prev(p: &J) -> bool {
    ["zero", "nonzero", "holds"]
        .iter()
        .any(|k| p.get(k).map(J::arr).unwrap_or(&[]).iter().any(|x| x.str().contains("R_prev")))
}

/// `predicate {zero, nonzero, member, holds}` (§4.1): each part optional; the
/// expression parts are lists of strings, `member` a list of tuples, `holds` a
/// list of registry calls with the spec's argument lists.
pub(super) fn closed_predicate(p: &J) -> Result<(), String> {
    only(p, &["zero", "nonzero", "member", "holds"], "predicate")?;
    exprs_list(p.get("zero"), "predicate.zero")?;
    exprs_list(p.get("nonzero"), "predicate.nonzero")?;
    if let Some(m) = p.get("member") {
        if !matches!(m, J::Arr(xs) if xs.iter().all(|x| matches!(x, J::Arr(_)))) {
            return Err("predicate.member must be a list of tuples".into());
        }
    }
    let hs: &[J] = match p.get("holds") {
        None => &[],
        Some(J::Arr(xs)) if xs.iter().all(|x| matches!(x, J::Str(_))) => xs,
        Some(_) => return Err("predicate.holds must be a list of calls".into()),
    };
    for h in hs {
        let call = h.str().trim();
        let name = call.split('(').next().unwrap_or("").trim();
        if !HOLDS_REGISTRY.contains(&name) {
            return Err(format!("unknown built-in predicate '{name}' in holds"));
        }
        let args: Option<Vec<&str>> = call
            .strip_prefix(name)
            .map(str::trim)
            .and_then(|r| r.strip_prefix('('))
            .and_then(|r| r.strip_suffix(')'))
            .map(|r| r.split(',').map(str::trim).collect());
        let want = holds_args(name);
        if args.as_deref() != Some(want) {
            return Err(format!("holds call '{call}': {name} takes ({})", want.join(", ")));
        }
    }
    if spec_v02() && p.obj().is_empty() {
        return Err("predicate needs at least one part (v0.2)".into());
    }
    Ok(())
}

pub(super) fn closed_invariant(i: &J) -> Result<(), String> {
    match i {
        J::Str(_) => Ok(()),
        J::Arr(xs) => xs.iter().try_for_each(closed_invariant),
        J::Obj(_) => {
            only(i, &["predicate", "name", "over"], "invariant").map_err(|e| {
                format!(
                    "{} not allowed",
                    e.replace("field(s) ", "invariant keys ").replace(" not defined in invariant", "")
                )
            })?;
            let Some(p) = i.get("predicate") else { return Err("invariant object needs predicate".into()) };
            closed_predicate(p)?;
            match i.get("over") {
                None if mentions_r_prev(p) => Err("a two-state predicate (R_prev) needs over = 'step'".into()),
                None => Ok(()),
                Some(J::Str(o)) if o == "step" => Ok(()),
                Some(o) => Err(format!("over must be 'step', got {o:?}")),
            }
        }
        _ => Err("invariant must be a string, an object or a list".into()),
    }
}
