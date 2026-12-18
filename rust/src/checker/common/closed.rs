use super::json::J;
use super::spec::{spec_v02, spec_v02_shapes};
use super::v02::v02_claim;
use super::validate::{closed_invariant, closed_predicate, exprs_list, int_or_ratio, mentions_r_prev, only, POLICIES};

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
