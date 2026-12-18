use super::dispatch::check;
use super::live::legacy_live_count;
use super::value::{Fail, R};
use crate::checker::common::{self, closed_objects, parse_json, J};
use crate::library::growth;
use crate::library::growth::GrowState;

/// Judge one suite entry exactly as `causal_set_suite` does (envelope, then
/// the claim). Shared with the `granum_check` binary. Ok = PASS, Err = FAIL.
pub fn judge_entry(e: &J) -> R<()> {
    common::v02_envelope(e).map_err(|m| Fail::F(crate::FormatError::new(m)))?;
    let c = e.get("check").ok_or_else(|| Fail::F(crate::FormatError::new("entry: missing required 'check'")))?;
    check(c)
}

/// Judge one `format_tests` item exactly as `causal_set_suite` does. Shared
/// with the `granum_check` binary.
pub fn judge_format_test(e: &J) -> R<()> {
    if let Some(entry) = e.get("entry") {
        return judge_entry(entry);
    }
    let c = e.get("check").ok_or_else(|| Fail::F(crate::FormatError::new("format_test: missing required 'check'")))?;
    check(c)
}

pub fn run_causal_set_suite() {
    let default = concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/causal_sets/causal_set_suite.json");
    let path = std::env::var("CAUSAL_SUITE").unwrap_or_else(|_| default.to_string());
    let path = path.as_str();
    let Ok(text) = std::fs::read_to_string(path) else {
        eprintln!("suite not found at {path}; skipping");
        return;
    };
    let suite = parse_json(&text);
    let entries = suite.get("entries").unwrap().arr();
    let mut fails = Vec::new();
    for e in entries {
        let id = e.get("id").unwrap().str();
        match judge_entry(e) {
            Ok(()) => println!("PASS  {id}"),
            Err(Fail::K(k) | Fail::KS(k, _)) => {
                println!("FAIL  {id}: crate raised {k}; suite expects success");
                fails.push(id.to_string());
            }
            Err(Fail::F(f)) => {
                println!("FAIL  {id}: {f}");
                fails.push(id.to_string());
            }
            Err(Fail::U(s)) => {
                println!("SKIP {id} ({s})");
            }
            Err(Fail::M(s)) => {
                println!("FAIL  {id}: {s}");
                fails.push(id.to_string());
            }
        }
    }
    println!("\ncausal-set suite: {}/{} pass", entries.len() - fails.len(), entries.len());
    // format_tests: each must be refused with a FormatError (not a kernel code, not a pass)
    let fts = suite.get("format_tests").map(J::arr).unwrap_or(&[]);
    let mut ft_ok = 0;
    for e in fts {
        let id = e.get("id").unwrap().str();
        let want = e.get("expect_format_error").map(J::str).unwrap_or("");
        match judge_format_test(e) {
            Err(Fail::F(f)) if f.matches(want) => {
                ft_ok += 1;
                println!("PASS  {id} ({f})");
            }
            Err(Fail::F(f)) => {
                println!("FAIL  {id}: format error {f:?}, suite expects text {want:?}");
                fails.push(id.to_string());
            }
            Ok(()) => {
                println!("FAIL  {id}: accepted; suite expects FormatError {want:?}");
                fails.push(id.to_string());
            }
            Err(Fail::K(k) | Fail::KS(k, _)) => {
                println!("FAIL  {id}: kernel error {k}; suite expects FormatError {want:?}");
                fails.push(id.to_string());
            }
            Err(Fail::U(s)) => {
                println!("SKIP {id} ({s})");
            }
            Err(Fail::M(s)) => {
                println!("FAIL  {id}: {s}; suite expects FormatError {want:?}");
                fails.push(id.to_string());
            }
        }
    }
    println!("causal-set format tests: {ft_ok}/{} pass", fts.len());
    println!(
        "legacy live{{psi,B,policy,states_k_max}} entries checked via the documented mapping: {}",
        legacy_live_count()
    );
    assert!(fails.is_empty(), "disagreements: {fails:?}");
}

/// The `inputs: "all"` / `"exists"` search tries exactly the down-closed stems
/// of each state; over every natural causet with k <= 4 (51 states) that is 407
/// stems, the PR-03 step count. (An earlier note quoted 471; an independent Python
/// enumeration also gives 407, so that figure is reported, not assumed.)
pub fn run_stem_count_up_to_four() {
    let mut total = 0usize;
    for k in 0..=4 {
        for s in growth::natural_causets(k).unwrap() {
            total += growth::stems(&GrowState::from_pasts(s.pasts.clone())).len();
        }
    }
    assert_eq!(total, 407);
}

/// Closed objects (v0.1.1): unknown fields in live / predicate / exhaustive /
/// factorization items are format errors; other objects are open.
pub fn run_closed_objects_rules() {
    let bad = parse_json(
        r#"{"method":"process","input":"stem","live":{"within":1,"predicate":{"holds":["newborn_is_post(R)"]},"inputs":"none","starts":"reachable","states_k_max":1}}"#,
    );
    assert!(closed_objects(&bad).unwrap_err().contains("inputs = 'none'"));
    let bad = parse_json(
        r#"{"method":"process","certificate":{"factorization":[{"of":"x","c":1,"factors":["x"],"extra":1}]}}"#,
    );
    assert!(closed_objects(&bad).unwrap_err().contains("'extra'"));
    let ok = parse_json(r#"{"method":"process","growth":{"delta":1,"cap":3,"anything":2},"id":"Z"}"#);
    assert!(closed_objects(&ok).is_ok());
}
