#![allow(clippy::unwrap_used, clippy::expect_used)]
//! Adversarial audit suite (AU-01 .. AU-21).
//! Every case is checked directly against `granum_kernel::checker::judge_claim_text`,
//! validated against `tests/audit_cases/manifest.json`, and asserted for its exact
//! `(verdict, tag)` pair.

use std::collections::BTreeMap;
use std::path::PathBuf;

use granum_kernel::checker::common::{parse_json_strict, J, JExt};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf()
}

#[test]
fn adversarial_audit_cases_au01_to_au21() {
    let dir = repo_root().join("tests").join("audit_cases");
    let manifest_src = std::fs::read_to_string(dir.join("manifest.json")).expect("read manifest.json");
    let manifest = parse_json_strict(&manifest_src).expect("parse manifest.json");
    let mut manifest_allowed: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for item in manifest.arr() {
        let id = item.get("id").map(J::str).unwrap_or("").to_string();
        let allowed: Vec<String> = item
            .get("acceptable_verdicts")
            .map(J::arr)
            .unwrap_or(&[])
            .iter()
            .map(|v| v.str().to_string())
            .collect();
        manifest_allowed.insert(id, allowed);
    }

    // Exact expected (verdict, tag) per case; each verdict must also appear in manifest.json.
    let expected: &[(&str, &str, Option<&str>)] = &[
        ("AU-01", "reject", Some("Overflow")),
        ("AU-02", "reject", Some("Overflow")),
        ("AU-03", "reject", Some("KindMismatch")),
        ("AU-04", "reject", Some("NotInGrain")),
        ("AU-05", "skip", None),
        ("AU-06", "format_error", None),
        ("AU-07", "undetermined", Some("EstimateAsExact[undetermined]")),
        ("AU-08", "format_error", None),
        ("AU-09", "format_error", None),
        ("AU-10", "reject", None),
        ("AU-11", "reject", Some("DivisionByZero")),
        ("AU-12", "pass", None),
        ("AU-13", "format_error", None),
        ("AU-14", "format_error", None),
        ("AU-15", "reject", Some("DivisionByZero")),
        ("AU-16", "pass", None),
        ("AU-17", "reject", None),
        ("AU-18", "undetermined", Some("EstimateAsExact[undetermined]")),
        ("AU-19", "pass", None),
        ("AU-20", "pass", None),
        ("AU-21", "skip", None),
    ];

    assert_eq!(manifest_allowed.len(), expected.len(), "manifest.json and audit_cases.rs case count mismatch");

    for &(id, want_verdict, want_tag) in expected {
        let allowed = manifest_allowed.get(id).expect("id present in manifest.json");
        assert!(
            allowed.iter().any(|v| v == want_verdict),
            "{id}: pinned verdict '{want_verdict}' is not in manifest.json acceptable_verdicts {allowed:?}"
        );
        let path = dir.join(format!("{id}.json"));
        let src = std::fs::read_to_string(&path).expect("read audit case");
        let out = granum_kernel::checker::judge_claim_text(&src, None);
        assert_eq!(
            out.verdict,
            want_verdict,
            "{id}: verdict '{}' != '{want_verdict}'; full output: {}",
            out.verdict,
            out.line()
        );
        assert_eq!(
            out.tag.as_deref(),
            want_tag,
            "{id}: tag {:?} != {want_tag:?}; full output: {}",
            out.tag,
            out.line()
        );
    }
}
