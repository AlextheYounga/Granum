//! Shared test-harness parsers: a minimal JSON reader and the suites'
//! expression language (no external crates).

mod claim_rules;
mod closed_objects;
mod construct;
mod error_paths;
mod expr;
mod json;
mod spec;

pub(crate) use claim_rules::no_floats;
pub use claim_rules::{
    comparison_rules, source_objects, v02_envelope, COMPARISONS, KINDS, METHODS, ORDER_EXPECT_RESERVED,
};
pub use closed_objects::{closed_objects, HOLDS_REGISTRY, POLICIES};
pub use construct::{
    construct_build, construct_kind, construct_root, fill_slot, precheck_slot, slot_kind, Built, CKind, ConstructErr,
    Sealed, SlotErr, CONSTRUCT_RULES,
};
pub use error_paths::{a1_parse, detail_matches, error_path, is_layer_path};
pub use expr::{lex, parse_expr, Ep, Tok, E};
pub use json::{parse_json, parse_json_strict, J, P};
pub use spec::{spec_v011, spec_v02, spec_v02_shapes, with_spec, SpecMode};
