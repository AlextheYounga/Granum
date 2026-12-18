use super::spec::spec_v02_shapes;

/// A1 grammar (ADDENDUM A1): `<path> ": " <free text>`, `<path>` = one or more
/// `.`-separated segments `[A-Za-z][A-Za-z0-9_]*`. Returns the segments and the
/// (non-semantic) text, or None if `d` is not in the grammar.
#[allow(dead_code)]
pub fn a1_parse(d: &str) -> Option<(Vec<&str>, &str)> {
    let (path, text) = d.split_once(": ")?;
    let seg_ok = |s: &&str| {
        let mut cs = s.chars();
        cs.next().is_some_and(|c| c.is_ascii_alphabetic()) && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
    };
    let segs: Vec<&str> = path.split('.').collect();
    segs.iter().all(seg_ok).then_some((segs, text))
}

/// Is this path in the schema's `constructor_layer` (KindMismatch) grammar,
/// segment-wise? `order.R | order.strict_form | conv_pair.(P|S) |
/// (strict_form.)?construct(.(P|S))?(.(to_strict|to_reflexive).arg)+`.
#[allow(dead_code)]
pub fn is_layer_path(segs: &[&str]) -> bool {
    let layers = |mut r: &[&str]| {
        if r.is_empty() {
            return false;
        }
        while let [ctor, "arg", rest @ ..] = r {
            if !matches!(*ctor, "to_strict" | "to_reflexive") {
                return false;
            }
            r = rest;
        }
        r.is_empty()
    };
    match segs {
        ["order", "R" | "strict_form"] | ["conv_pair", "P" | "S"] => true,
        ["strict_form", "construct", rest @ ..] => layers(rest),
        ["construct", "P" | "S", rest @ ..] if layers(rest) => true,
        ["construct", rest @ ..] => layers(rest),
        _ => false,
    }
}

/// The A1 path a kernel error carries (GRANUM_SPEC=0.2): only a KindMismatch whose
/// detail parses in the A1 grammar with a `constructor_layer` path (A4.6).
#[allow(dead_code)]
pub fn error_path(e: &crate::KernelError) -> Option<Vec<String>> {
    if !spec_v02_shapes() || e.code != crate::ErrorCode::KindMismatch {
        return None;
    }
    let (segs, _) = a1_parse(&e.detail)?;
    is_layer_path(&segs).then(|| segs.iter().map(|s| (*s).to_string()).collect())
}

/// Compare a reject's `expect_detail` with a kernel error (both runners).
/// GRANUM_SPEC=0.2: an `expect_detail` in the A1 grammar is compared with the
/// KindMismatch's path, exactly and segment-wise, as written (no re-rooting;
/// the text is never compared). Otherwise, and for every other code
/// (CertificateInvalid, EstimateAsExact, …) and in legacy modes, the bare
/// spec 4.2 detail tag is compared (`perm`, `trans`, `undetermined`, …).
#[allow(dead_code)]
pub fn detail_matches(want: &str, e: &crate::KernelError) -> Result<(), String> {
    if spec_v02_shapes() && e.code == crate::ErrorCode::KindMismatch {
        if let Some((segs, _)) = a1_parse(want) {
            return match error_path(e) {
                Some(got) if got.iter().map(String::as_str).eq(segs.iter().copied()) => Ok(()),
                Some(got) => Err(format!("crate detail path [{}]; suite expects [{}]", got.join("."), segs.join("."))),
                None => Err(format!("crate KindMismatch carries no A1 path ({e}); suite expects [{}]", segs.join("."))),
            };
        }
    }
    match e.code.detail_tag() {
        Some(got) if got == want => Ok(()),
        Some(got) => Err(format!("crate detail [{got}]; suite expects [{want}] ({e})")),
        None => Err(format!("crate error {} carries no detail tag; suite expects [{want}] ({e})", e.code)),
    }
}
