//! Independent runner for the Causal Set Theorist's suite
//! (`../tests/causal_sets/causal_set_suite.json`, read-only).
//!
//! Written from KERNEL_SPEC_v0 and the entry fields only (it does not call or
//! port `verify.py`). Every check goes through the crate: kernel `Rel`,
//! `Order`/`StrictOrder` (POCert/SPOCert), `Perm`/`Order2D`, `conv_pair`,
//! `AnyOrder::require_order` (UncertifiedOrder), `Est`/`Bound`; library
//! `orders`, `growth` (sequential growth as a kernel `Process`, run by
//! `kernel::process::run` / `bounded_live`) and `mpoly` (identity).
//!
//! The test fails on any disagreement and prints both outputs.

mod builtins;
mod compare;
mod eval;
mod exhaustive;
mod live;
mod math;
mod measure;
mod order_identity;
mod process;
mod runners;
mod values;

pub use runners::{
    check, judge_entry, judge_format_test, run_causal_set_suite, run_closed_objects_rules, run_stem_count_up_to_four,
};
pub use values::{Fail, R};
