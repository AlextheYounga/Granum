//! Unified claim checker module (`algebra` + `causal` halves) shared by the
//! conformance tests and the `ul_check` CLI binary.
//!
//! Routing between halves is strictly semantic (§4.1): non-semantic metadata
//! (`area`, `source`, `id`, `title`, `claim`, `notes`) is never inspected.
#![allow(missing_docs)]

pub mod algebra;
pub mod causal;
pub mod common;

use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{ErrorCode, EstDetail, FormatError, KernelError};
use common::{parse_json_strict, with_spec, SpecMode, J};

pub const KERNEL_VERSION: &str = "ul_kernel v0.2";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SuiteHalf {
    Wildberger,
    Causal,
}

impl SuiteHalf {
    pub fn name(self) -> &'static str {
        match self {
            SuiteHalf::Wildberger => "wildberger",
            SuiteHalf::Causal => "causal",
        }
    }
}

/// One line of `ul_check` output.
#[derive(Debug, Clone)]
pub struct Out {
    pub verdict: &'static str,
    pub tag: Option<String>,
    pub path: Option<String>,
    pub reason: String,
    pub matches_expected: Option<bool>,
    pub expected: Option<String>,
    pub partial: bool,
    pub id: Option<String>,
    pub suite: Option<SuiteHalf>,
}

impl Out {
    pub fn new(verdict: &'static str, reason: impl Into<String>) -> Out {
        Out {
            verdict,
            tag: None,
            path: None,
            reason: reason.into(),
            matches_expected: None,
            expected: None,
            partial: false,
            id: None,
            suite: None,
        }
    }

    pub fn exit_code(&self) -> i32 {
        match self.verdict {
            "format_error" => 2,
            "skip" => 3,
            "internal_error" => 4,
            _ => 0,
        }
    }

    pub fn line(&self) -> String {
        let me = self.matches_expected.map_or("null", |b| if b { "true" } else { "false" });
        format!(
            "{{\"verdict\":{},\"tag\":{},\"path\":{},\"reason\":{},\"matches_expected\":{},\"expected\":{},\"partial\":{},\"id\":{},\"suite\":{},\"kernel\":{}}}",
            esc(self.verdict),
            opt(self.tag.as_deref()),
            opt(self.path.as_deref()),
            esc(&short(&self.reason)),
            me,
            opt(self.expected.as_deref()),
            self.partial,
            opt(self.id.as_deref()),
            opt(self.suite.map(SuiteHalf::name)),
            esc(KERNEL_VERSION)
        )
    }
}

fn esc(s: &str) -> String {
    let mut o = String::with_capacity(s.len().saturating_add(2));
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if u32::from(c) < 0x20 => o.push_str(&format!("\\u{:04x}", u32::from(c))),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn opt(s: Option<&str>) -> String {
    s.map_or_else(|| "null".to_string(), esc)
}

fn short(s: &str) -> String {
    const MAX: usize = 300;
    if s.chars().count() <= MAX {
        s.to_string()
    } else {
        let mut t: String = s.chars().take(MAX).collect();
        t.push('…');
        t
    }
}

fn kernel_out(e: &KernelError) -> Out {
    let undet = e.code == ErrorCode::EstimateAsExact(Some(EstDetail::Undetermined));
    let mut o = Out::new(
        if undet { "undetermined" } else { "reject" },
        if undet {
            format!("comparison is undetermined at the declared bounds: {e}")
        } else {
            format!("kernel rejected the claim: {e}")
        },
    );
    o.tag = Some(e.code.to_string());
    o.path = common::error_path(e).map(|p| p.join("."));
    o
}

fn mismatch_out(m: &str) -> Out {
    Out::new("reject", format!("the kernel's exact result differs from the claim: {m}"))
}

fn format_out(f: &FormatError) -> Out {
    Out::new("format_error", format!("claim refused as malformed: {}", f.message))
}

fn alg_out(r: &algebra::R<bool>) -> Out {
    use algebra::Fail;
    match r {
        Ok(true) => Out::new("pass", "claim verified exactly by the kernel"),
        Ok(false) => {
            let mut o = Out::new("skip", "partially checked: numeric parts pass; symbolic certificate not checked");
            o.partial = true;
            o
        }
        Err(Fail::Unsupported(why)) => Out::new("skip", format!("not supported by this kernel: {why}")),
        Err(Fail::Kernel(e)) => kernel_out(e),
        Err(Fail::Mismatch(m)) => mismatch_out(m),
        Err(Fail::Format(f)) => format_out(f),
    }
}

fn judge_algebra(e: &J) -> Out {
    if e.get("expect_format_error").is_some() {
        let want = e.get("expect_format_error").map(J::str).unwrap_or("").to_string();
        let r = algebra::judge_format_test(e);
        let mut o = alg_out(&r);
        o.matches_expected = Some(matches!(&r, Err(algebra::Fail::Format(f)) if f.matches(&want)));
        o.expected = Some(format!("FormatError: {want}"));
        return o;
    }
    let outer = algebra::judge_entry(e);
    let c = e.get("check");
    if c.and_then(|c| c.get("method")).map(J::str) != Some("reject") {
        return alg_out(&outer);
    }
    let want = c.and_then(|c| c.get("expect_error")).map(J::str).unwrap_or("").to_string();
    let detail = c.and_then(|c| c.get("expect_detail")).map(J::str);
    let mut o = match &outer {
        Err(algebra::Fail::Format(_) | algebra::Fail::Unsupported(_)) => alg_out(&outer),
        _ => match c.and_then(|c| c.get("inner")) {
            Some(inner) => alg_out(&algebra::check(inner)),
            None => alg_out(&outer),
        },
    };
    if o.verdict == "pass" {
        o.reason = "the kernel accepted the inner claim (no error raised)".into();
    }
    o.matches_expected = match &outer {
        Ok(_) => Some(true),
        Err(algebra::Fail::Unsupported(_)) => None,
        Err(_) => Some(false),
    };
    o.expected = (!want.is_empty()).then(|| detail.map_or_else(|| want.clone(), |d| format!("{want}[{d}]")));
    o
}

fn cau_out(r: &causal::R<()>) -> Out {
    use causal::Fail;
    match r {
        Ok(()) => Out::new("pass", "claim verified exactly by the kernel"),
        Err(Fail::K(e) | Fail::KS(e, _)) => kernel_out(e),
        Err(Fail::M(m)) => mismatch_out(m),
        Err(Fail::F(f)) => format_out(f),
    }
}

fn judge_causal(e: &J) -> Out {
    if e.get("expect_format_error").is_some() {
        let want = e.get("expect_format_error").map(J::str).unwrap_or("").to_string();
        let r = causal::judge_format_test(e);
        let mut o = cau_out(&r);
        o.matches_expected = Some(matches!(&r, Err(causal::Fail::F(f)) if f.matches(&want)));
        o.expected = Some(format!("FormatError: {want}"));
        return o;
    }
    let outer = causal::judge_entry(e);
    let c = e.get("check");
    if c.and_then(|c| c.get("method")).map(J::str) != Some("reject") {
        return cau_out(&outer);
    }
    let want = c.and_then(|c| c.get("expect_error")).map(J::str).unwrap_or("").to_string();
    let detail = c.and_then(|c| c.get("expect_detail")).map(J::str);
    let mut o = match &outer {
        Err(causal::Fail::F(_)) => cau_out(&outer),
        _ => match c.and_then(|c| c.get("inner")) {
            Some(inner) => cau_out(&causal::check(inner)),
            None => cau_out(&outer),
        },
    };
    if o.verdict == "pass" {
        o.reason = "the kernel accepted the inner claim (no error raised)".into();
    }
    o.matches_expected = Some(outer.is_ok());
    o.expected = (!want.is_empty()).then(|| detail.map_or_else(|| want.clone(), |d| format!("{want}[{d}]")));
    o
}

// ----------------------------------------------------------------------------- semantic routing (§4.1)

/// Semantic `check` keys used exclusively by the causal-set half.
const CAUSAL_KEYS: &[&str] = &[
    "model",
    "growth",
    "dynamics",
    "measure",
    "expect_est",
    "expect_exact",
    "tags",
    "estimator",
    "expect_class",
    "covariant_form",
    "strict_form",
    "rule",
];

/// Expression built-ins used exclusively by the causal-set half.
const CAUSAL_FNS: &[&str] = &[
    "antichain_partition",
    "aut_cert",
    "aut_count",
    "avg_of_2d",
    "bd_action",
    "binom",
    "bound_interval",
    "chain_cover",
    "class_sums",
    "closure",
    "comparable_pairs",
    "count_2d",
    "count_labeled",
    "count_natural",
    "count_unlabeled",
    "eq12_vs_eq6",
    "eq_exact",
    "eq_rel",
    "est",
    "est_le",
    "estimator",
    "exact_est",
    "exists_linext",
    "gamma_ratio",
    "icard",
    "interval",
    "is_2d",
    "is_lovely",
    "is_order",
    "is_strict",
    "lightcone",
    "links",
    "max_antichains",
    "maximal",
    "minimal",
    "mm_f",
    "mm_f_gamma",
    "mono",
    "n_linext",
    "nat_label",
    "natural_rel",
    "newborn_is_post",
    "nint",
    "nlinks",
    "order2d",
    "ordering_fraction",
    "pairs",
    "pasts_unchanged",
    "perm",
    "perm_reverse",
    "prob",
    "ranks",
    "reduction",
    "refl_rel",
    "rel",
    "rel_is_order",
    "rel_rows",
    "reverse",
    "size",
    "strict_order",
    "to_order",
    "top_maximal",
    "vpoly",
    "vpow2",
    "width",
];

fn has_causal_structure(j: &J) -> bool {
    match j {
        J::Obj(kv) => kv.iter().any(|(k, v)| CAUSAL_KEYS.contains(&k.as_str()) || has_causal_structure(v)),
        J::Arr(a) => a.iter().any(has_causal_structure),
        J::Str(s) => has_causal_call(s),
        _ => false,
    }
}

fn has_causal_call(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let st = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let name = &s[st..i];
            let mut j = i;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'(' && CAUSAL_FNS.contains(&name) {
                return true;
            }
        } else {
            i += 1;
        }
    }
    false
}

/// Route a claim strictly from its semantic `check` payload (§4.1: non-semantic
/// metadata such as `area`, `source`, `id`, `title`, and `notes` is ignored).
pub fn detect_half(e: &J) -> SuiteHalf {
    let target = e.get("entry").unwrap_or(e);
    let payload = target.get("check").unwrap_or(target);
    if has_causal_structure(payload) {
        SuiteHalf::Causal
    } else {
        SuiteHalf::Wildberger
    }
}

fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    p.downcast_ref::<&str>()
        .map(|s| (*s).to_string())
        .or_else(|| p.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "unexpected internal panic".into())
}

/// Judge a single JSON claim string under v0.2 rules.
///
/// - Malformed JSON returns `"format_error"` (exit code 2) without panicking.
/// - Unexpected internal panics return `"internal_error"` (exit code 4), never
///   masked as `"format_error"`.
pub fn judge_claim_text(text: &str, explicit_half: Option<SuiteHalf>) -> Out {
    let e = match parse_json_strict(text) {
        Ok(J::Obj(kv)) => J::Obj(kv),
        Ok(_) => return Out::new("format_error", "input is not a JSON object (expected one suite entry)"),
        Err(m) => return Out::new("format_error", format!("input is not valid JSON: {m}")),
    };
    let half = explicit_half.unwrap_or_else(|| detect_half(&e));
    let id = e.get("id").map(|i| i.str().to_string()).filter(|s| !s.is_empty());
    let judged = catch_unwind(AssertUnwindSafe(|| {
        with_spec(SpecMode::V02, || match half {
            SuiteHalf::Wildberger => judge_algebra(&e),
            SuiteHalf::Causal => judge_causal(&e),
        })
    }));
    let mut o = judged.unwrap_or_else(|p| Out::new("internal_error", format!("internal checker panic: {}", panic_text(p.as_ref()))));
    o.id = id;
    o.suite = Some(half);
    o
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn malformed_json_is_format_error_not_internal_error() {
        let out = judge_claim_text("{not valid json", None);
        assert_eq!(out.verdict, "format_error");
        assert_eq!(out.exit_code(), 2);

        let trailing = judge_claim_text("{\"id\": \"X\"} extra", None);
        assert_eq!(trailing.verdict, "format_error");
        assert_eq!(trailing.exit_code(), 2);
    }

    #[test]
    fn routing_ignores_non_semantic_metadata() {
        // A Wildberger claim with causal metadata (`area` + `source[].ref`) must still route to Wildberger.
        let wild_scrambled = r#"{
            "id": "RT-SCRAMBLED",
            "kind": "exact",
            "area": "order-basics",
            "source": [{"ref": "RS99", "where": "s1"}],
            "check": {
                "method": "compute",
                "inputs": {"Q1": 9, "Q2": 16, "Q3": 25},
                "claims": [["Q1 + Q2", "Q3"]]
            }
        }"#;
        let out_w = judge_claim_text(wild_scrambled, None);
        assert_eq!(out_w.suite, Some(SuiteHalf::Wildberger));
        assert_eq!(out_w.verdict, "pass", "reason: {}", out_w.reason);

        // A causal claim with Wildberger metadata (`area` + `source[].ref`) must still route to Causal.
        let causal_scrambled = r#"{
            "id": "CS-SCRAMBLED",
            "kind": "exact",
            "area": "rational-trigonometry",
            "source": [{"ref": "W-CHROMO", "where": "p.1"}],
            "check": {
                "method": "compute",
                "inputs": {},
                "claims": [["is_order(refl_rel(3, [[0,1],[1,2],[0,2]]))", "1"]]
            }
        }"#;
        let out_c = judge_claim_text(causal_scrambled, None);
        assert_eq!(out_c.suite, Some(SuiteHalf::Causal));
        assert_eq!(out_c.verdict, "pass", "reason: {}", out_c.reason);
    }
}
