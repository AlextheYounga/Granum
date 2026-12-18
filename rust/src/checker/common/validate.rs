use super::json::J;
use super::spec::spec_v02;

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
