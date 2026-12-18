# Granum (`granum_kernel`) — Base-Unit Mathematics Verification Kernel

A small, exact, finitist verification kernel for **discrete, base-unit, rational mathematics**, written in zero-dependency Rust (`#![forbid(unsafe_code)]`).

---

## Big Picture

Most mainstream proof assistants (such as Lean, Coq, or Isabelle) are built on foundations that accommodate completed infinities, uncomputable real numbers, and impredicative higher-order logic. Even when classical axioms are omitted, their trusted kernels still bake in completed infinite function spaces, infinitary inductive types, abstract quotients, and proof erasure.

This project explores a different foundation:

- **Every quantity has a declared base unit (*grain*) and explicit finite bound (*width*).** There are no bare, infinitely divisible magnitudes and no floating-point approximations.
- **Exact arithmetic and finitary algebra.** Rationals are concrete reduced pairs `(n, d)` with verified nonzero denominators; modular arithmetic (`Z/n`) requires explicit inverse witnesses; polynomial identities and sum-of-squares claims are checked algebraically.
- **Sealed finite structures.** Finite partial orders, strict orders, 2D orders, permutations, and finite fields can only be constructed by passing explicit finite checks (`refl`, `antisym`, `trans`, `irrefl`, `perm`).
- **Explicit separation of exact values and estimates.** Estimates (`Est`) must carry declared error bounds and cannot be compared to exact values by exact equality.
- **Small enough to audit.** The trusted kernel core (`rust/src/kernel/`) is ~3,100 lines of pure, safe Rust with zero external crates.

For a deeper explanation of the underlying philosophy—and a technical breakdown of why we chose not to build on Lean 4's C++ kernel—see [WHY_NOT_LEAN.md](WHY_NOT_LEAN.md).

---

## What Is Included (v0.2 Prototype)

- **Trusted kernel (`rust/src/kernel/`):** bounded naturals and integers (`scalar`), base-unit grains (`grain`), length/measure kinds (`measure`), finite sets and multisets (`finset`, `multiset`), finite relations and sealed orders (`relation`, `order`), prime fields (`fp`), bounded processes with invariants and bounded liveness (`process`), bounded estimates (`estimate`), and typed error codes (`error`).
- **Exact math library (`rust/src/library/`):** reduced rationals (`rat`), modular arithmetic with unit witnesses (`zmod`), chromogeometry / rational trigonometry (`chromo`), univariate and multivariate polynomials (`poly`, `mpoly`), order utilities (`orders`), and sequential causal-set growth (`growth`).
- **Single-claim CLI (`granum_check`):** reads a JSON claim from a file or stdin and prints a one-line JSON verdict (`pass`, `reject`, `undetermined`, `skip`, or `format_error`) with exact error tags.
- **Conformance suites (`tests/`):** two independent test suites covering rational geometry / polynomial algebra (`tests/wildberger_suite.json`) and finite orders / causal sets (`tests/causal_sets/causal_set_suite.json`).
- **Specifications & schemas (`docs/`, `schemas/`):** the frozen kernel spec, v0.2 addendum, closed JSON schemas, console grammar draft, and a transparent audit of which rules Rust enforces at compile time versus runtime (`docs/NOT_ENFORCED.md`).

---

## Quick Start

Requires Rust 1.85+ (no external crate downloads required).

```sh
cd rust

# Run the full unit and conformance test suites
cargo test --release

# Verify strict lints (no unsafe, no floats, no unchecked arithmetic)
cargo clippy --all-targets

# Build the single-claim CLI checker
cargo build --release --bin granum_check
```

See [docs/USAGE_granum_check.md](docs/USAGE_granum_check.md) for examples of passing individual claims to `granum_check`.

---

## Honest Caveats (Prototype Status)

This is an early v0.2 reference kernel prototype, not yet a finished programming language:

1. **No human-readable surface syntax yet.** Claims are currently passed as structured JSON certificates or constructed in Rust. A draft human-readable grammar is in [docs/CONSOLE_GRAMMAR.md](docs/CONSOLE_GRAMMAR.md), but a parser is not yet wired up.
2. **Runtime enforcement in Rust.** Because `granum_kernel` is a Rust library rather than a standalone compiler, widths, grains, and kinds are checked at runtime, and Rust cannot statically prevent downstream user code from importing floats or writing non-terminating process steps. Every gap is documented in [docs/NOT_ENFORCED.md](docs/NOT_ENFORCED.md).
3. **128-bit scalar ceiling in v0.** v0 does not yet include finite big-integer backing, so suite claims requiring widths above 128 bits are explicitly reported as `SKIP` rather than silently truncated.
4. **General symbolic proofs.** The kernel checks concrete finite certificates and polynomial identities; a general algebraic proof layer for arbitrarily large finite symbolic statements is planned for future versions.

---

## Repository Map

```text
.
├── README.md
├── WHY_NOT_LEAN.md                         # Philosophy & technical comparison with Lean 4
├── docs/
│   ├── KERNEL_SPEC_v0.1.1.md               # Core kernel specification
│   ├── KERNEL_SPEC_v0.2_ADDENDUM.md        # v0.2 specification updates
│   ├── NOT_ENFORCED.md                     # Compile-time vs. runtime enforcement audit
│   ├── USAGE_granum_check.md                   # CLI checker usage guide
│   └── CONSOLE_GRAMMAR.md                  # Draft surface grammar
├── rust/
│   ├── Cargo.toml                          # Zero-dependency crate, strict lints
│   ├── src/kernel/                         # Trusted core (~3,100 lines)
│   ├── src/library/                        # Rationals, polynomials, chromogeometry, growth
│   ├── src/bin/granum_check.rs                 # Single-claim CLI verifier
│   └── tests/                              # Conformance & format-rule test runners
├── schemas/
│   ├── envelope_and_algebra.schema.json    # Closed v0.2 JSON schema (envelope & algebra)
│   └── causal.schema.json                  # Closed v0.2 JSON schema (orders & causal sets)
└── tests/
    ├── wildberger_suite.json               # Algebra & rational geometry conformance suite
    └── causal_sets/causal_set_suite.json   # Finite orders & causal-set conformance suite
```

### Trusted Computing Base (v0.2)

- Core kernel primitives (`rust/src/kernel/`): ~3,145 lines
- Arithmetic & certificate library (`rust/src/library/`): ~3,358 lines
- Unified JSON claim checker & CLI (`rust/src/checker/`, `rust/src/format.rs`, `rust/src/lib.rs`, `rust/src/bin/granum_check.rs`): ~5,763 lines
- **Total end-to-end `granum_check` TCB:** ~12,266 lines of zero-dependency, `#![forbid(unsafe_code)]`, float-free Rust (target architecture: sub-3,000-line uniform trusted kernel).
