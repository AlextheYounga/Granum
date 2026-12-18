use super::compare::{jshow, m_compute, new_ctx, slot_fail};
use super::live::legacy_live_count;
use super::order_identity::{m_identity, m_order};
use super::process::m_process;
use super::values::{ferr, kerr, m, need_order, state_matches, state_show, Fail, CV, R};
use crate::checker::common::{self, closed_objects, parse_json, spec_v011, spec_v02_shapes, J};
use crate::library::growth;
use crate::library::growth::GrowState;
use crate::{conv_pair, ErrorCode};

pub fn check(c: &J) -> R<()> {
    if c.get("uses_hypotheses").is_some() {
        return ferr("claim-level uses_hypotheses (it belongs in certificate)");
    }
    if spec_v011() {
        closed_objects(c).map_err(|e| Fail::F(crate::FormatError::new(e)))?;
    }
    match c.get("method").map(J::str).unwrap_or("") {
        "compute" => m_compute(c),
        "order" => m_order(c),
        "identity" => m_identity(c),
        "conv_pair" if spec_v02_shapes() => {
            let k = c.get("construct");
            for (x, strict) in [("P", false), ("S", true)] {
                common::precheck_slot(c.get(x), k.and_then(|k| k.get(x)), strict, &format!("conv_pair.{x}"))
                    .map_err(slot_fail)?;
            }
            let p =
                common::fill_slot(c.get("P"), k.and_then(|k| k.get("P")), false, "conv_pair.P").map_err(slot_fail)?;
            let s =
                common::fill_slot(c.get("S"), k.and_then(|k| k.get("S")), true, "conv_pair.S").map_err(slot_fail)?;
            match (p, s) {
                (common::Sealed::Order(p), common::Sealed::Strict(s)) => Ok(conv_pair(&p, &s)?),
                _ => kerr(ErrorCode::KindMismatch, "conv_pair needs (Order, StrictOrder)"),
            }
        }
        "conv_pair" => {
            let cx = new_ctx(c)?;
            let pv = cx.eval_str(
                c.get("P").ok_or_else(|| Fail::F(crate::FormatError::new("check missing required 'P'")))?.str(),
            )?;
            let CV::Strict(sv) = cx.eval_str(
                c.get("S").ok_or_else(|| Fail::F(crate::FormatError::new("check missing required 'S'")))?.str(),
            )?
            else {
                return kerr(ErrorCode::UncertifiedOrder, "conv_pair: S must be a StrictOrder");
            };
            conv_pair(need_order(&pv)?, &sv)?;
            Ok(())
        }
        "process" => m_process(c),
        "all" => {
            let Some(J::Arr(subs)) = c.get("checks") else {
                return ferr("all: 'checks' must be a non-empty array");
            };
            if subs.is_empty() {
                return ferr("all: 'checks' must be non-empty");
            }
            for sub in subs {
                check(sub)?;
            }
            Ok(())
        }
        "reject" => {
            let want = c
                .get("expect_error")
                .ok_or_else(|| Fail::F(crate::FormatError::new("reject: missing required 'expect_error'")))?
                .str();
            let inner =
                c.get("inner").ok_or_else(|| Fail::F(crate::FormatError::new("reject: missing required 'inner'")))?;
            let r = check(inner);
            if let Some(ce) = c.get("expect_counterexample") {
                match &r {
                    Err(Fail::KS(_, st)) if state_matches(st, ce) => {}
                    Err(Fail::KS(_, st)) => {
                        return m(format!("counterexample: crate {}, suite {}", state_show(st), jshow(ce)))
                    }
                    _ => return m("suite expects a counterexample; crate reported none"),
                }
            }
            let r = match r {
                Err(Fail::KS(e, _)) => Err(Fail::K(e)),
                o => o,
            };
            match r {
                Err(Fail::K(e)) => {
                    if e.code.name() != want {
                        return m(format!("crate raised {e}; suite expects {want}"));
                    }
                    if let Some(d) = c.get("expect_detail") {
                        common::detail_matches(d.str(), &e).map_err(Fail::M)?;
                    }
                    if let Some(st) = c.get("expect_at_step").and_then(J::int) {
                        if e.step.map(i128::from) != Some(st) {
                            return m(format!("crate error at step {:?}; suite expects {st}", e.step));
                        }
                    }
                    Ok(())
                }
                Err(Fail::M(s)) => m(format!("inner check disagreed instead of raising {want}: {s}")),
                Err(Fail::KS(..)) => m("unreachable"),
                Err(Fail::F(f)) => m(format!("entry refused as malformed ({f}); suite expects {want}")),
                Err(Fail::U(u)) => Err(Fail::U(u)),
                Ok(()) => m(format!("crate accepted; suite expects {want}")),
            }
        }
        x => Err(Fail::U(format!("unsupported method {x}"))),
    }
}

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
