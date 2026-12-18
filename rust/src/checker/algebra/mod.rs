//! Conformance runner: checks `granum_kernel` against the shared algebra suite
//! (`../tests/wildberger_suite.json`, read-only).
//!
//! Supported methods: `compute`, `grid`, `identity`, `sos`, `sos_multi`,
//! `process` (bounded numeric runs via the kernel's `Process`/`run`), `reject`,
//! and `all`. Only `mset` box arithmetic (`Box[w]`), `Z`/`N` scalar domains
//! wider than 128 bits, `decimal` display checks, and symbolic/inductive
//! process proofs remain SKIP/PARTIAL.
//!
//! The test fails only on a FAIL (a supported check giving a different answer or
//! a different error code than the suite expects).

mod compute;
mod dispatch;
mod domains;
mod eval;
mod exhaustive;
mod grid;
mod live;
mod order;
mod process;
mod sos;
mod suite;
mod symbolic_domain;
mod typed_compute;
mod value;
mod zmod;

pub use dispatch::check;
pub use suite::{judge_entry, judge_format_test, run_shared_suite};
pub use value::{Fail, R};
