# Granum (`granum_kernel`) — Base-Unit Mathematics Verification Kernel & Language

**Granum** is a deterministic, zero-float, finite-certificate verification kernel—and evolving formal language—for **discrete, base-unit, rational mathematics**, written in zero-dependency Rust (`#![forbid(unsafe_code)]`).

Granum sits in the gap between heavyweight general-purpose proof assistants (Lean, Rocq/Coq, Isabelle) on one side and informal floating-point scientific scripts on the other.

---

## Big Picture

Most mainstream proof assistants are built on foundations that accommodate completed infinities, uncomputable real numbers, and impredicative higher-order logic. Even when classical axioms are omitted, their trusted kernels still bake in completed infinite function spaces, infinitary inductive types, abstract quotients, and proof erasure.

Granum explores a different foundation:

- **Every quantity has a declared base unit (*grain*), measure *kind*, and explicit finite bound (*width*).** There are no bare, infinitely divisible magnitudes, no floating-point approximations, and no root extraction (`sqrt` is structurally omitted).
- **Exact arithmetic and finitary algebra.** Rationals (`Rat`) are concrete reduced pairs backed by zero-dependency 1024-bit finite `BigInt`s with verified nonzero denominators; modular arithmetic (`Z/n`) requires explicit inverse witnesses; polynomial identities and sum-of-squares certificates are checked algebraically.
- **Sealed finite structures.** Finite partial orders, strict orders, 2D orders, permutations, and finite fields can only be constructed by passing explicit finite checks (`refl`, `antisym`, `trans`, `irrefl`, `perm`).
- **Explicit separation of exact values and estimates (`Est[τ]`).** Estimates must carry declared error bounds from a sealed registry (`RegCert`), cannot coerce to exact values or use `=`, and compare via root-free, exact squared-rational three-valued tests (`True | False | Undetermined`).
- **Small enough to audit.** The trusted kernel core (`rust/src/kernel/`) is ~3,689 lines of pure, safe Rust with zero external crates.

For a deeper explanation of the underlying philosophy—and a technical breakdown of why we chose not to build on Lean 4's C++ kernel—see [WHY_NOT_LEAN.md](WHY_NOT_LEAN.md).

---

## Where We Are (v0.2) vs. Where We're Going (v1.0)

**Today (v0.2)**, Granum is a **certified verification kernel and closed-schema JSON claim/certificate checker** (`granum_kernel` + `granum_check`). **By v1.0**, Granum is designed to become a **full finitist formal language and verification system**—where users write readable `.grn` definitions and proofs directly rather than authoring JSON certificates against hardcoded Rust registries.

| Dimension | Where We Are (`v0.2` — Current) | Where We're Going (`v0.3 → v1.0`) |
| --- | --- | --- |
| **System role** | Deterministic verification kernel & closed-schema JSON certificate checker (`granum_check`). | Full formal language and verification system (surface syntax + total core + checker). |
| **Surface syntax** | Structured JSON claims/certificates or direct Rust API calls (draft grammar in [docs/CONSOLE_GRAMMAR.md](docs/CONSOLE_GRAMMAR.md)). | Human-readable `.grn` surface syntax with parser, formatter, and interactive REPL. |
| **Finite integer backing** | Zero-dependency 1024-bit finite `BigInt` backs `Rat`, `mpoly`, SOS checks, and causal-set weights; kernel scalars (`Z[w]`/`N[w]`) still cap at `MAX_WIDTH = 128` (`width > 128` claims report `SKIP`). | Lift `Z[w]`/`N[w]` onto `BigInt` so all kernel scalars share arbitrary declared finite widths with zero silent truncation. |
| **Proofs & extensibility** | Concrete finite certificates, polynomial identities, SOS certificates, and bounded process traces checked against built-in registries. | Fold-based total core language (§2.5) and quantifier-free induction (§10 Q3) so users define new structures, orders, and estimators inside Granum itself. |
| **Quantized / hardware datapaths** | Syntactic width growth proves zero silent overflow in exact integer/ternary accumulators; narrowing is an explicit `Overflow` event. | Certified narrowing operators (shift, clip, round) paired with `Est[τ]` error bounds for fixed-point FPGA/ASIC and quantized/ternary ML datapaths. |
| **Verification & tooling** | Rust reference kernel + `granum_check` single-claim CLI (`89/89` Cargo tests; `0` conformance failures). | Independent Python reference checker for dual-implementation conformance, plus streaming batch oracle mode for neuro-symbolic proposer–verifier loops. |

---

## What Is Included (`v0.2`)

- **Trusted kernel (`rust/src/kernel/`):** 1024-bit finite `BigInt` (`bigint`), bounded naturals and integers (`scalar`), base-unit grains (`grain`), length/measure kinds (`measure`), finite sets and multisets (`finset`, `multiset`), finite relations and sealed orders (`relation`, `order`), prime fields (`fp`), bounded processes with invariants and bounded liveness (`process`), bounded estimates (`estimate`), and typed error codes (`error`).
- **Exact math library (`rust/src/library/`):** `BigInt`-backed reduced rationals (`rat`), modular arithmetic with unit witnesses (`zmod`), chromogeometry / rational trigonometry (`chromo`), univariate and multivariate polynomials + SOS checking (`poly`, `mpoly`), prime certificates (`primes`), order utilities (`orders`), estimate registry & root-free three-valued comparisons (`estreg`, `estcmp`), and sequential causal-set growth (`growth`).
- **Single-claim CLI (`granum_check`):** reads a JSON claim from a file or stdin and prints a one-line JSON verdict (`pass`, `reject`, `undetermined`, `skip`, `format_error`, or `internal_error`) with exact error tags and `"kernel": "granum v0.2"`.
- **Conformance suites (`tests/`):** two independent test suites covering rational geometry / polynomial algebra (`tests/wildberger_suite.json`) and finite orders / causal sets (`tests/causal_sets/causal_set_suite.json`).
- **Specifications & schemas (`docs/`, `schemas/`):** the frozen kernel spec, v0.2 addendum, closed JSON schemas, console grammar draft, and a transparent audit of which rules Rust enforces at compile time versus runtime (`docs/NOT_ENFORCED.md`).

---

## Quick Start

Requires Rust 1.85+ (no external crate downloads required).

```sh
cd rust

# Run the full unit, integration, doc-test, and conformance suites
cargo test --release

# Verify strict lints (no unsafe, no floats, no unchecked arithmetic)
cargo clippy --all-targets

# Build the single-claim CLI checker
cargo build --release --bin granum_check
```

See [docs/USAGE_granum_check.md](docs/USAGE_granum_check.md) for examples of passing individual claims to `granum_check`.

---

## Honest Caveats (`v0.2` Status)

1. **No parser for the surface syntax yet.** Claims are currently passed as closed-schema JSON certificates or constructed in Rust. A draft human-readable grammar is in [docs/CONSOLE_GRAMMAR.md](docs/CONSOLE_GRAMMAR.md).
2. **Runtime enforcement in Rust.** Because `granum_kernel` is a Rust library rather than a standalone compiler, widths, grains, and kinds are checked at runtime, and Rust cannot statically prevent downstream user code from importing floats or writing non-terminating process steps. Every gap is documented in [docs/NOT_ENFORCED.md](docs/NOT_ENFORCED.md).
3. **128-bit ceiling on `Z[w]`/`N[w]` scalars.** While `Rat` and symbolic polynomials now run on 1024-bit finite `BigInt`s, kernel `Z[w]`/`N[w]` scalars still cap at `MAX_WIDTH = 128`; suite claims requiring scalar widths above 128 bits explicitly report `SKIP` rather than silently truncating.
4. **General symbolic proofs.** `v0.2` checks concrete finite certificates and polynomial identities; user-defined inductive structures and quantifier-free induction are planned for `v1.0`.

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
│   ├── USAGE_granum_check.md               # CLI checker usage guide
│   └── CONSOLE_GRAMMAR.md                  # Draft surface grammar
├── rust/
│   ├── Cargo.toml                          # Zero-dependency crate (`granum_kernel`), strict lints
│   ├── src/kernel/                         # Trusted core (~3,689 lines, incl. 1024-bit BigInt)
│   ├── src/library/                        # Rationals, polynomials, chromogeometry, growth
│   ├── src/checker/                        # Unified JSON claim checker & semantic router
│   ├── src/bin/granum_check.rs             # Single-claim CLI verifier
│   └── tests/                              # Conformance & format-rule test runners
├── schemas/
│   ├── envelope_and_algebra.schema.json    # Closed v0.2 JSON schema (envelope & algebra)
│   └── causal.schema.json                  # Closed v0.2 JSON schema (orders & causal sets)
└── tests/
    ├── wildberger_suite.json               # Algebra & rational geometry conformance suite
    └── causal_sets/causal_set_suite.json   # Finite orders & causal-set conformance suite
```

### Trusted Computing Base (`v0.2`)

- Core kernel primitives (`rust/src/kernel/`): `3,689` lines (including the 1024-bit finite `BigInt` module)
- Arithmetic & certificate library (`rust/src/library/`): `3,480` lines
- Unified JSON claim checker & CLI (`rust/src/checker/`, `rust/src/format.rs`, `rust/src/lib.rs`, `rust/src/bin/granum_check.rs`): `5,921` lines
- **Total end-to-end `granum_check` TCB:** `13,090` lines of zero-dependency, `#![forbid(unsafe_code)]`, float-free Rust (target architecture: sub-3,000-line uniform trusted kernel).
