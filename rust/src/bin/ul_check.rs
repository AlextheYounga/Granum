//! `ul_check`: judge ONE suite claim (a single suite entry, JSON) with the
//! ul_kernel v0.2 rules and print exactly one line of JSON.
//!
//! The judgement is not reimplemented here: the conformance runners
//! `tests/suite.rs` (Wildberger half) and `tests/causal.rs` (causal-set half)
//! are compiled in as modules, and this binary calls their `judge_entry` /
//! `judge_format_test` / `check` functions, the same code path that
//! `cargo test --test suite|causal` and `run_conformance.sh` use.
//!
//! Usage: `ul_check [--suite wildberger|causal] [FILE]` (stdin when FILE is
//! absent or `-`). Exit codes: 0 judged (pass / reject / undetermined),
//! 2 unparseable input or format error, 3 skip (unsupported feature or only
//! partially checked).
#![forbid(unsafe_code)]
#![allow(clippy::print_stdout)]
// tests/common/mod.rs is loaded once by each runner module, as in the two test targets.
#![allow(clippy::duplicate_mod)]

#[path = "../../tests/suite.rs"]
mod suite;

#[path = "../../tests/causal.rs"]
mod causal;

use std::io::Read;
use std::panic::{catch_unwind, AssertUnwindSafe};

use suite::common::J;
use ul_kernel::{ErrorCode, EstDetail, KernelError};

const KERNEL: &str = "ul_kernel v0.2";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Half {
    Wildberger,
    Causal,
}

impl Half {
    fn name(self) -> &'static str {
        match self {
            Half::Wildberger => "wildberger",
            Half::Causal => "causal",
        }
    }
}

/// One line of output.
struct Out {
    verdict: &'static str,
    tag: Option<String>,
    path: Option<String>,
    reason: String,
    matches_expected: Option<bool>,
    expected: Option<String>,
    partial: bool,
    id: Option<String>,
    suite: Option<Half>,
}

impl Out {
    fn new(verdict: &'static str, reason: impl Into<String>) -> Out {
        Out { verdict, tag: None, path: None, reason: reason.into(), matches_expected: None, expected: None, partial: false, id: None, suite: None }
    }
    fn exit_code(&self) -> i32 {
        match self.verdict {
            "format_error" => 2,
            "skip" => 3,
            _ => 0,
        }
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

impl Out {
    fn line(&self) -> String {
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
            opt(self.suite.map(Half::name)),
            esc(KERNEL)
        )
    }
}

/// A kernel error as a verdict: `undetermined` for EstimateAsExact[undetermined]
/// (ADDENDUM A4.5), `reject` for every other code.
fn kernel_out(e: &KernelError) -> Out {
    let undet = e.code == ErrorCode::EstimateAsExact(Some(EstDetail::Undetermined));
    let mut o = Out::new(
        if undet { "undetermined" } else { "reject" },
        if undet { format!("comparison is undetermined at the declared bounds: {e}") } else { format!("kernel rejected the claim: {e}") },
    );
    o.tag = Some(e.code.to_string());
    o.path = suite::common::error_path(e).map(|p| p.join("."));
    o
}

fn mismatch_out(m: &str) -> Out {
    Out::new("reject", format!("the kernel's exact result differs from the claim: {m}"))
}

fn format_out(f: &ul_kernel::FormatError) -> Out {
    Out::new("format_error", format!("claim refused as malformed: {}", f.message))
}

// ----------------------------------------------------------------------------- Wildberger half

fn w_out(r: &suite::R<bool>) -> Out {
    use suite::Fail;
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

fn judge_wildberger(e: &J) -> Out {
    if e.get("expect_format_error").is_some() {
        let want = e.get("expect_format_error").map(J::str).unwrap_or("").to_string();
        let r = suite::judge_format_test(e);
        let mut o = w_out(&r);
        // the harness counts any FormatError as a refusal for the intended class (v0.2)
        o.matches_expected = Some(matches!(r, Err(suite::Fail::Format(_))));
        o.expected = Some(format!("FormatError: {want}"));
        return o;
    }
    let outer = suite::judge_entry(e);
    let c = e.get("check");
    if c.and_then(|c| c.get("method")).map(J::str) != Some("reject") {
        return w_out(&outer);
    }
    let want = c.and_then(|c| c.get("expect_error")).map(J::str).unwrap_or("").to_string();
    let detail = c.and_then(|c| c.get("expect_detail")).map(J::str);
    let mut o = match &outer {
        // envelope / outer format refusal, or an unsupported inner: report as such
        Err(suite::Fail::Format(_) | suite::Fail::Unsupported(_)) => w_out(&outer),
        _ => match c.and_then(|c| c.get("inner")) {
            Some(inner) => w_out(&suite::check(inner)),
            None => w_out(&outer),
        },
    };
    if o.verdict == "pass" {
        o.reason = "the kernel accepted the inner claim (no error raised)".into();
    }
    o.matches_expected = match &outer {
        Ok(_) => Some(true),
        Err(suite::Fail::Unsupported(_)) => None,
        Err(_) => Some(false),
    };
    o.expected = (!want.is_empty()).then(|| detail.map_or_else(|| want.clone(), |d| format!("{want}[{d}]")));
    o
}

// ----------------------------------------------------------------------------- causal half

fn c_out(r: &causal::R<()>) -> Out {
    use causal::Fail;
    match r {
        Ok(()) => Out::new("pass", "claim verified exactly by the kernel"),
        Err(Fail::K(e) | Fail::KS(e, _)) => kernel_out(e),
        Err(Fail::M(m)) => mismatch_out(m),
        Err(Fail::F(f)) => format_out(f),
    }
}

fn judge_causal(text: &str) -> Out {
    let e = causal::common::parse_json(text);
    if e.get("expect_format_error").is_some() {
        let want = e.get("expect_format_error").map(causal::common::J::str).unwrap_or("").to_string();
        let r = causal::judge_format_test(&e);
        let mut o = c_out(&r);
        o.matches_expected = Some(matches!(&r, Err(causal::Fail::F(f)) if f.matches(&want)));
        o.expected = Some(format!("FormatError: {want}"));
        return o;
    }
    let outer = causal::judge_entry(&e);
    let c = e.get("check");
    if c.and_then(|c| c.get("method")).map(causal::common::J::str) != Some("reject") {
        return c_out(&outer);
    }
    let want = c.and_then(|c| c.get("expect_error")).map(causal::common::J::str).unwrap_or("").to_string();
    let detail = c.and_then(|c| c.get("expect_detail")).map(causal::common::J::str);
    let mut o = match &outer {
        Err(causal::Fail::F(_)) => c_out(&outer),
        _ => match c.and_then(|c| c.get("inner")) {
            Some(inner) => c_out(&causal::check(inner)),
            None => c_out(&outer),
        },
    };
    if o.verdict == "pass" {
        o.reason = "the kernel accepted the inner claim (no error raised)".into();
    }
    o.matches_expected = Some(outer.is_ok());
    o.expected = (!want.is_empty()).then(|| detail.map_or_else(|| want.clone(), |d| format!("{want}[{d}]")));
    o
}

// ----------------------------------------------------------------------------- which half

const CAUSAL_AREAS: [&str; 7] = ["2d-orders", "bd-action", "counting", "estimates", "myrheim-meyer", "order-basics", "process"];
const WILD_AREAS: [&str; 10] = [
    "algebraic-calculus",
    "box-arithmetic",
    "chromogeometry",
    "divisor-hypotheses",
    "hyper-catalan",
    "inequalities",
    "kernel-discipline",
    "processes",
    "rational-trigonometry",
    "universal-hyperbolic-geometry",
];
/// Check keys only the causal half uses.
const CAUSAL_KEYS: [&str; 7] = ["model", "growth", "dynamics", "measure", "expect_est", "expect_exact", "tags"];

fn has_key(j: &J, keys: &[&str]) -> bool {
    match j {
        J::Obj(kv) => kv.iter().any(|(k, v)| keys.contains(&k.as_str()) || has_key(v, keys)),
        J::Arr(a) => a.iter().any(|v| has_key(v, keys)),
        _ => false,
    }
}

/// Heuristic (use `--suite` to be explicit): `area`, then `source[].ref`,
/// then causal-only check keys; default Wildberger.
fn detect(e: &J) -> Half {
    let e = e.get("entry").unwrap_or(e);
    let area = e.get("area").map(J::str).unwrap_or("");
    if CAUSAL_AREAS.contains(&area) {
        return Half::Causal;
    }
    if WILD_AREAS.contains(&area) {
        return Half::Wildberger;
    }
    let refs: Vec<&str> = e.get("source").map(J::arr).unwrap_or(&[]).iter().filter_map(|s| s.get("ref").map(J::str)).collect();
    let causal_ref = |r: &&str| matches!(*r, "RS99" | "SPEC" | "BD10" | "DG13" | "SURYA") || r.starts_with("OEIS-");
    if refs.iter().any(causal_ref) {
        return Half::Causal;
    }
    if !refs.is_empty() {
        return Half::Wildberger;
    }
    if has_key(e, &CAUSAL_KEYS) {
        return Half::Causal;
    }
    Half::Wildberger
}

// ----------------------------------------------------------------------------- input

/// Parse with the harness's JSON reader (it panics on malformed text; that
/// becomes a format error here). Trailing non-whitespace is refused.
fn parse_strict(text: &str) -> Result<J, String> {
    let r = catch_unwind(|| {
        let mut p = suite::common::P { s: text.as_bytes(), i: 0 };
        let v = p.val();
        p.ws();
        (v, p.i)
    });
    match r {
        Ok((v, end)) if end >= text.len() => match v {
            J::Obj(_) => Ok(v),
            _ => Err("input is not a JSON object (expected one suite entry)".into()),
        },
        Ok(_) => Err("trailing characters after the JSON object".into()),
        Err(_) => Err("input is not valid JSON".into()),
    }
}

fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    p.downcast_ref::<&str>().map(|s| (*s).to_string()).or_else(|| p.downcast_ref::<String>().cloned()).unwrap_or_else(|| "internal error".into())
}

const USAGE: &str = "usage: ul_check [--suite wildberger|causal] [FILE|-]   (reads one suite entry JSON from FILE or stdin)";

fn run() -> Out {
    let mut half: Option<Half> = None;
    let mut file: Option<String> = None;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                std::process::exit(0);
            }
            "--suite" => match args.next().as_deref() {
                Some("wildberger") => half = Some(Half::Wildberger),
                Some("causal") => half = Some(Half::Causal),
                other => return Out::new("format_error", format!("bad --suite value {other:?}; {USAGE}")),
            },
            _ if file.is_none() => file = Some(a),
            _ => return Out::new("format_error", format!("unexpected argument {a:?}; {USAGE}")),
        }
    }
    let text = match file.as_deref() {
        None | Some("-") => {
            let mut s = String::new();
            match std::io::stdin().read_to_string(&mut s) {
                Ok(_) => s,
                Err(e) => return Out::new("format_error", format!("cannot read stdin: {e}")),
            }
        }
        Some(p) => match std::fs::read_to_string(p) {
            Ok(s) => s,
            Err(e) => return Out::new("format_error", format!("cannot read {p}: {e}")),
        },
    };
    let e = match parse_strict(&text) {
        Ok(e) => e,
        Err(m) => return Out::new("format_error", m),
    };
    let half = half.unwrap_or_else(|| detect(&e));
    let id = e.get("id").map(|i| i.str().to_string()).filter(|s| !s.is_empty());
    let judged = catch_unwind(AssertUnwindSafe(|| match half {
        Half::Wildberger => judge_wildberger(&e),
        Half::Causal => judge_causal(&text),
    }));
    let mut o = judged.unwrap_or_else(|p| Out::new("format_error", format!("claim is missing a required field or has the wrong shape ({})", panic_text(p.as_ref()))));
    o.id = id;
    o.suite = Some(half);
    o
}

fn main() {
    // Always v0.2 semantics, whatever the caller's environment says. Set
    // before anything reads it (single-threaded at this point).
    std::env::set_var("UL_SPEC", "0.2");
    // The harness code panics (unwrap) on malformed claims; we turn that into
    // a format_error, so keep the default hook from printing to stderr.
    std::panic::set_hook(Box::new(|_| {}));
    let o = run();
    println!("{}", o.line());
    std::process::exit(o.exit_code());
}
