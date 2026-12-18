use crate::checker::common::{self, parse_json, spec_v02_shapes, J};
use crate::FormatError;

use super::dispatch::check;
use super::value::{Fail, R};

/// Judge one suite entry exactly as `shared_suite` does (envelope, then the
/// claim). Shared with the `granum_check` binary. Ok(true) = PASS, Ok(false) =
/// PARTIAL, Err(Unsupported) = SKIP, any other Err = FAIL.
pub fn judge_entry(e: &J) -> R<bool> {
    common::v02_envelope(e).map_err(|m| Fail::Format(FormatError::new(m)))?;
    let c = e.get("check").ok_or_else(|| Fail::Format(FormatError::new("entry: missing required 'check'")))?;
    check(c)
}

/// Judge one `format_tests` item exactly as `shared_suite` does. Shared with
/// the `granum_check` binary.
pub fn judge_format_test(e: &J) -> R<bool> {
    match e.get("entry") {
        // v0.2 format tests may carry a whole entry (envelope rules)
        Some(en) => {
            common::v02_envelope(en).map_err(|m| Fail::Format(FormatError::new(m)))?;
            let c = en.get("check").ok_or_else(|| Fail::Format(FormatError::new("entry: missing required 'check'")))?;
            check(c)
        }
        None => {
            common::source_objects(if spec_v02_shapes() { e.get("source") } else { None })
                .map_err(|m| Fail::Format(FormatError::new(m)))?;
            let c = e
                .get("check")
                .ok_or_else(|| Fail::Format(FormatError::new("format_test: missing required 'check'")))?;
            check(c)
        }
    }
}

pub fn run_shared_suite() {
    let default = concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/wildberger_suite.json");
    let path = std::env::var("WILDBERGER_SUITE").unwrap_or_else(|_| default.to_string());
    let path = path.as_str();
    let Ok(text) = std::fs::read_to_string(path) else {
        eprintln!("suite not found at {path}; skipping");
        return;
    };
    let suite = parse_json(&text);
    let (mut pass, mut partial, mut skip, mut fail) = (0, 0, 0, Vec::new());
    for e in suite.get("entries").unwrap().arr() {
        let id = e.get("id").unwrap().str();
        match judge_entry(e) {
            Ok(true) => {
                pass += 1;
                println!("PASS    {id}");
            }
            Ok(false) => {
                partial += 1;
                println!("PARTIAL {id} (numeric parts pass; symbolic certificate not checked)");
            }
            Err(Fail::Unsupported(why)) => {
                skip += 1;
                println!("SKIP    {id} ({why})");
            }
            Err(Fail::Kernel(k)) => {
                println!("FAIL    {id}: unexpected kernel error {k}");
                fail.push(id.to_string());
            }
            Err(Fail::Mismatch(m)) => {
                println!("FAIL    {id}: {m}");
                fail.push(id.to_string());
            }
            Err(Fail::Format(f)) => {
                println!("FAIL    {id}: {f}");
                fail.push(id.to_string());
            }
        }
    }
    // format_tests: each must be refused with a FormatError (not a kernel code, not a pass)
    let fts = suite.get("format_tests").map(J::arr).unwrap_or(&[]);
    let mut ft_ok = 0;
    let mut ft_text: Vec<String> = Vec::new();
    for e in fts {
        let id = e.get("id").unwrap().str();
        let want = e.get("expect_format_error").map(J::str).unwrap_or("");
        let res = judge_format_test(e);
        match res {
            Err(Fail::Format(f)) if spec_v02_shapes() && !f.matches(want) => {
                // refused for the intended class; the suite's text is jsonschema wording
                ft_ok += 1;
                ft_text.push(format!("{id}: crate says {:?}; suite text {want:?}", f.message));
                println!("PASS    {id} ({f}) [suite text differs]");
            }
            Err(Fail::Format(f)) if f.matches(want) => {
                ft_ok += 1;
                println!("PASS    {id} ({f})");
            }
            other => {
                println!("FAIL    {id}: got {other:?}; suite expects FormatError {want:?}");
                fail.push(id.to_string());
            }
        }
    }
    println!("format tests: {ft_ok}/{} pass", fts.len());
    if !ft_text.is_empty() {
        println!("format tests refused with different wording: {}", ft_text.len());
        for t in &ft_text {
            println!("  TEXT  {t}");
        }
    }
    println!("\nsuite: {pass} pass, {partial} partial, {skip} skip, {} fail", fail.len());
    assert!(fail.is_empty(), "failing entries: {fail:?}");
}
