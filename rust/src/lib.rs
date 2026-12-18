//! # granum_kernel — finite, exact kernel for Granum (explicit-grain mathematics) (v0.3)
//!
//! Reference implementation of the runtime checks of `KERNEL_SPEC_v0.3.md`.
//!
//! * No floating point anywhere (lints + a source-scan test), no reals, no
//!   infinite objects.
//! * Every value has a declared **width**, **grain** and **kind**; result widths
//!   follow the spec's conservative syntactic rules (`+`: `max+1`, `×`: `w1+w2`),
//!   so arithmetic is exact by construction. Narrowing is explicit and yields
//!   `Overflow`. Nothing wraps.
//! * Division only accepts a [`NonZero`] divisor.
//! * Every public function is total: failures are [`KernelError`]s carrying the
//!   spec's [`ErrorCode`]s, never panics.
//!
//! Layout: [`kernel`] (trusted: scalars, grains, sets, multisets, relations,
//! certified orders, `F[p]`, kinded measures, processes, estimates) and
//! [`library`] (built on the kernel: rationals, chromogeometry, polynumbers).
//! Rules Rust cannot enforce statically are logged in `NOT_ENFORCED.md`.
#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]

pub mod checker;
pub mod format;
pub mod kernel;
pub mod library;

pub use format::FormatError;
pub use kernel::bigint::BigInt;
pub use kernel::error::{CertDetail, ErrorCode, EstDetail, KResult, KernelError};
pub use kernel::estimate::{Bound, Est, EstCmp, EstimatorBound, RegCert, Tri};
pub use kernel::finset::{Elem, Fin, Set};
pub use kernel::fp::{Field, Fp};
pub use kernel::grain::{FormId, Grain, Kind, SiteId};
pub use kernel::measure::{Form, Pt};
pub use kernel::multiset::MSet;
pub use kernel::order::{conv_pair, AnyOrder, Order, Order2D, Perm, StrictOrder};
pub use kernel::process::{run, Emit, Process, Trace};
pub use kernel::projection::{LossyLedger, Plurality, Projection, RecoverableLedger};
pub use kernel::relation::Rel;
pub use kernel::scalar::{NonZero, Tern, N, Z};
pub use library::abstraction::{
    alexandrov_profile, decimate, order_volume_count, verify_vertex_transitive, CoarsenCert, CoarsenMode,
    CongruenceCert, FiniteMachine, NondetQuotient,
};
pub use library::chromo::Colour;
pub use library::field::ExactField;
pub use library::rat::Rat;
pub use library::symmetry::{
    presets, GrainMatrix, QtyRat, SiteSpec, Space, SymCert, SymKind, TransportCert, TransportEdge,
};

#[cfg(test)]
mod source_scan {
    //! No float type or float literal suffix may appear in the library sources
    //! (lints cover arithmetic; this covers everything else).
    const SOURCES: &[(&str, &str)] = &[
        ("lib.rs", include_str!("lib.rs")),
        ("format.rs", include_str!("format.rs")),
        ("kernel/bigint/arithmetic.rs", include_str!("kernel/bigint/arithmetic.rs")),
        ("kernel/bigint/division.rs", include_str!("kernel/bigint/division.rs")),
        ("kernel/bigint/limbs.rs", include_str!("kernel/bigint/limbs.rs")),
        ("kernel/bigint/mod.rs", include_str!("kernel/bigint/mod.rs")),
        ("kernel/error.rs", include_str!("kernel/error.rs")),
        ("kernel/estimate.rs", include_str!("kernel/estimate.rs")),
        ("kernel/finset.rs", include_str!("kernel/finset.rs")),
        ("kernel/fp.rs", include_str!("kernel/fp.rs")),
        ("kernel/grain.rs", include_str!("kernel/grain.rs")),
        ("kernel/measure.rs", include_str!("kernel/measure.rs")),
        ("kernel/mod.rs", include_str!("kernel/mod.rs")),
        ("kernel/multiset.rs", include_str!("kernel/multiset.rs")),
        ("kernel/order.rs", include_str!("kernel/order.rs")),
        ("kernel/process.rs", include_str!("kernel/process.rs")),
        ("kernel/projection.rs", include_str!("kernel/projection.rs")),
        ("kernel/relation.rs", include_str!("kernel/relation.rs")),
        ("kernel/scalar.rs", include_str!("kernel/scalar.rs")),
        ("library/abstraction.rs", include_str!("library/abstraction.rs")),
        ("library/chromo.rs", include_str!("library/chromo.rs")),
        ("library/estcmp.rs", include_str!("library/estcmp.rs")),
        ("library/estreg.rs", include_str!("library/estreg.rs")),
        ("library/field.rs", include_str!("library/field.rs")),
        ("library/growth.rs", include_str!("library/growth.rs")),
        ("library/mod.rs", include_str!("library/mod.rs")),
        ("library/mpoly/grid.rs", include_str!("library/mpoly/grid.rs")),
        ("library/mpoly/mod.rs", include_str!("library/mpoly/mod.rs")),
        ("library/mpoly/nonzero.rs", include_str!("library/mpoly/nonzero.rs")),
        ("library/mpoly/poly.rs", include_str!("library/mpoly/poly.rs")),
        ("library/mpoly/rat_fn.rs", include_str!("library/mpoly/rat_fn.rs")),
        ("library/mpoly/sos.rs", include_str!("library/mpoly/sos.rs")),
        ("library/orders.rs", include_str!("library/orders.rs")),
        ("library/poly.rs", include_str!("library/poly.rs")),
        ("library/primes.rs", include_str!("library/primes.rs")),
        ("library/rat.rs", include_str!("library/rat.rs")),
        ("library/symmetry.rs", include_str!("library/symmetry.rs")),
        ("library/zmod.rs", include_str!("library/zmod.rs")),
        ("checker/algebra/compute.rs", include_str!("checker/algebra/compute.rs")),
        ("checker/algebra/dispatch.rs", include_str!("checker/algebra/dispatch.rs")),
        ("checker/algebra/domains.rs", include_str!("checker/algebra/domains.rs")),
        ("checker/algebra/eval.rs", include_str!("checker/algebra/eval.rs")),
        ("checker/algebra/exhaustive.rs", include_str!("checker/algebra/exhaustive.rs")),
        ("checker/algebra/grid.rs", include_str!("checker/algebra/grid.rs")),
        ("checker/algebra/live.rs", include_str!("checker/algebra/live.rs")),
        ("checker/algebra/mod.rs", include_str!("checker/algebra/mod.rs")),
        ("checker/algebra/order.rs", include_str!("checker/algebra/order.rs")),
        ("checker/algebra/process.rs", include_str!("checker/algebra/process.rs")),
        ("checker/algebra/sos.rs", include_str!("checker/algebra/sos.rs")),
        ("checker/algebra/suite.rs", include_str!("checker/algebra/suite.rs")),
        ("checker/algebra/symbolic_domain.rs", include_str!("checker/algebra/symbolic_domain.rs")),
        ("checker/algebra/typed_compute.rs", include_str!("checker/algebra/typed_compute.rs")),
        ("checker/algebra/value.rs", include_str!("checker/algebra/value.rs")),
        ("checker/algebra/zmod.rs", include_str!("checker/algebra/zmod.rs")),
        ("checker/causal/arithmetic.rs", include_str!("checker/causal/arithmetic.rs")),
        ("checker/causal/builtins.rs", include_str!("checker/causal/builtins.rs")),
        ("checker/causal/comparisons.rs", include_str!("checker/causal/comparisons.rs")),
        ("checker/causal/compute.rs", include_str!("checker/causal/compute.rs")),
        ("checker/causal/dispatch.rs", include_str!("checker/causal/dispatch.rs")),
        ("checker/causal/eval.rs", include_str!("checker/causal/eval.rs")),
        ("checker/causal/exhaustive.rs", include_str!("checker/causal/exhaustive.rs")),
        ("checker/causal/identity.rs", include_str!("checker/causal/identity.rs")),
        ("checker/causal/live.rs", include_str!("checker/causal/live.rs")),
        ("checker/causal/measure.rs", include_str!("checker/causal/measure.rs")),
        ("checker/causal/mod.rs", include_str!("checker/causal/mod.rs")),
        ("checker/causal/order.rs", include_str!("checker/causal/order.rs")),
        ("checker/causal/process.rs", include_str!("checker/causal/process.rs")),
        ("checker/causal/relations.rs", include_str!("checker/causal/relations.rs")),
        ("checker/causal/suite.rs", include_str!("checker/causal/suite.rs")),
        ("checker/causal/value.rs", include_str!("checker/causal/value.rs")),
        ("checker/common/closed_objects.rs", include_str!("checker/common/closed_objects.rs")),
        ("checker/common/construct.rs", include_str!("checker/common/construct.rs")),
        ("checker/common/error_paths.rs", include_str!("checker/common/error_paths.rs")),
        ("checker/common/expr.rs", include_str!("checker/common/expr.rs")),
        ("checker/common/json.rs", include_str!("checker/common/json.rs")),
        ("checker/common/mod.rs", include_str!("checker/common/mod.rs")),
        ("checker/common/spec.rs", include_str!("checker/common/spec.rs")),
        ("checker/common/claim_rules.rs", include_str!("checker/common/claim_rules.rs")),
        ("checker/mod.rs", include_str!("checker/mod.rs")),
        ("checker/v03.rs", include_str!("checker/v03.rs")),
    ];

    #[test]
    fn no_float_tokens_in_sources() {
        // Built at runtime so this file does not contain the tokens itself.
        let banned = [["f", "32"].concat(), ["f", "64"].concat()];
        for (name, src) in SOURCES {
            for tok in src.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                for b in &banned {
                    let literal_suffix = tok.ends_with(b.as_str()) && tok.starts_with(|c: char| c.is_ascii_digit());
                    assert!(!(tok == b.as_str() || literal_suffix), "float token `{tok}` found in {name}");
                }
            }
        }
    }

    fn count_rs_sources(dir: &std::path::Path) -> usize {
        let Ok(entries) = std::fs::read_dir(dir) else { return 0 };
        entries
            .flatten()
            .map(|entry| {
                let path = entry.path();
                if path.is_dir() {
                    count_rs_sources(&path)
                } else if path.extension().is_some_and(|ext| ext == "rs") {
                    1
                } else {
                    0
                }
            })
            .sum()
    }

    #[test]
    fn source_list_is_complete() {
        // Guard against adding a module without scanning it.
        let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let n = ["kernel", "library", "checker"].iter().map(|dir| count_rs_sources(&src.join(dir))).sum::<usize>();
        assert_eq!(n.saturating_add(2), SOURCES.len());
    }
}
