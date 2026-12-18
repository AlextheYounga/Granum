#![allow(clippy::unwrap_used, clippy::expect_used)]
//! Adversarial audit suite (AU-01 .. AU-21).
//! Every case is checked directly against `granum_kernel::checker::judge_claim_text`
//! and asserted against the acceptable verdicts in `tests/audit_cases/manifest.json`.

use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf()
}

#[test]
fn adversarial_audit_cases_au01_to_au21() {
    let dir = repo_root().join("tests").join("audit_cases");
    // Expected acceptable verdicts per case (stricter than or equal to manifest.json).
    let expected: &[(&str, &[&str])] = &[
        ("AU-01", &["reject", "format_error"]),
        ("AU-02", &["reject", "format_error"]),
        ("AU-03", &["reject"]),
        ("AU-04", &["reject", "format_error"]),
        ("AU-05", &["reject", "format_error", "skip"]),
        ("AU-06", &["reject", "format_error"]),
        ("AU-07", &["undetermined", "reject"]),
        ("AU-08", &["format_error"]),
        ("AU-09", &["reject", "format_error"]),
        ("AU-10", &["reject"]),
        ("AU-11", &["reject"]),
        ("AU-12", &["pass"]),
        ("AU-13", &["format_error"]),
        ("AU-14", &["format_error", "reject"]),
        ("AU-15", &["reject"]),
        ("AU-16", &["pass"]),
        ("AU-17", &["reject"]),
        ("AU-18", &["undetermined"]),
        ("AU-19", &["pass"]),
        ("AU-20", &["pass"]),
        ("AU-21", &["pass", "skip"]),
    ];
    for (id, allowed) in expected {
        let path = dir.join(format!("{id}.json"));
        let src = std::fs::read_to_string(&path).expect("read audit case");
        let out = granum_kernel::checker::judge_claim_text(&src, None);
        assert!(
            allowed.contains(&out.verdict),
            "{id}: verdict '{}' not in {allowed:?}; full output: {}",
            out.verdict,
            out.line()
        );
    }
}
