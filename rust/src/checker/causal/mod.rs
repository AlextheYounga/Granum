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

mod arithmetic;
mod builtins;
mod comparisons;
mod compute;
mod dispatch;
mod eval;
mod exhaustive;
mod identity;
mod live;
mod measure;
mod order;
mod process;
mod relations;
mod suite;
mod value;

pub use dispatch::check;
pub use suite::{
    judge_entry, judge_format_test, run_causal_set_suite, run_closed_objects_rules, run_stem_count_up_to_four,
};
pub use value::{Fail, R};
