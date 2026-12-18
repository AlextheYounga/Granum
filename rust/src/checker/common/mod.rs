//! Shared test-harness parsers: a minimal JSON reader and the suites'
//! expression language (no external crates).

mod closed;
mod construct;
mod expr;
mod json;
mod paths;
mod spec;
mod v02;
mod validate;

pub use closed::closed_objects;
pub use construct::{
    construct_build, construct_kind, construct_root, fill_slot, precheck_slot, slot_kind, Built, CKind, ConstructErr,
    Sealed, SlotErr, CONSTRUCT_RULES,
};
pub use expr::{lex, parse_expr, Ep, Tok, E};
pub use json::{parse_json, parse_json_strict, J, P};
pub use paths::{a1_parse, detail_matches, error_path, is_layer_path};
pub use spec::{spec_v011, spec_v02, spec_v02_shapes, with_spec, SpecMode};
pub(crate) use v02::no_floats;
pub use v02::{comparison_rules, source_objects, v02_envelope, COMPARISONS, KINDS, METHODS, ORDER_EXPECT_RESERVED};
pub use validate::{HOLDS_REGISTRY, POLICIES};
