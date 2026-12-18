//! `granum_check`: judge ONE suite claim (a single suite entry, JSON) with the
//! `granum_kernel` v0.2/v0.3 rules and print exactly one line of JSON.
//!
//! Usage: `granum_check [--suite wildberger|causal] [FILE|-]` (stdin when FILE is
//! absent or `-`).
//! Exit codes:
//! - 0: judged (`pass`, `reject`, `undetermined`)
//! - 2: unparseable input or `format_error`
//! - 3: `skip` (unsupported feature or only partially checked)
//! - 4: `internal_error` (unexpected checker panic)
#![forbid(unsafe_code)]
#![allow(clippy::print_stdout)]

use std::io::Read;

use granum_kernel::checker::{judge_claim_text, Out, SuiteHalf};

const USAGE: &str =
    "usage: granum_check [--suite wildberger|causal] [FILE|-]   (reads one suite entry JSON from FILE or stdin)";

fn run() -> Out {
    let mut half: Option<SuiteHalf> = None;
    let mut file: Option<String> = None;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                std::process::exit(0);
            }
            "--suite" => match args.next().as_deref() {
                Some("wildberger" | "algebra") => half = Some(SuiteHalf::Wildberger),
                Some("causal") => half = Some(SuiteHalf::Causal),
                other => return Out::new("format_error", format!("bad --suite value {other:?}; {USAGE}")),
            },
            _ if a.starts_with('-') && a != "-" => {
                return Out::new("format_error", format!("unknown option {a:?}; {USAGE}"));
            }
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
    judge_claim_text(&text, half)
}

fn main() {
    let o = run();
    println!("{}", o.line());
    std::process::exit(o.exit_code());
}
