# Granum

**A deterministic, zero-float verification kernel—and evolving formal language—for discrete, explicit-grain, rational mathematics.**

Granum sits in the space between heavyweight general-purpose proof assistants (Lean, Rocq/Coq, Isabelle) on one side and informal floating-point scientific code on the other. Written in memory-safe Rust (`#![forbid(unsafe_code)]`)—the kernel and library are zero-dependency; the JSON checker parses claims with `serde_json`—it verifies exact algebraic, geometric, combinatorial, and discrete-process claims using finite certificates—with no floating-point arithmetic, no real numbers, no square roots, and no completed infinities.

---

## Why Granum Exists

Most scientific software silently rounds numbers into floating-point approximations, quietly mixes incompatible quantities, and treats noisy statistical estimates as if they were exact facts. Most formal proof assistants eliminate rounding errors, but do so atop classical set theory or infinitary type theories built around the continuum.

Granum takes a different starting point: **mathematics built from finite, indivisible grains and exact rational ratios.**

In practice, four everyday failure modes are ruled out by construction:

- **No floating-point drift.** Decimal literals like `0.5` are rejected by the lexer (`FloatLiteral`). Exact fractions are written as reduced integer pairs (`1/2`) backed by finite 1024-bit exact integers.
- **No silent mixing of incompatible measurements.** Every dimensional quantity carries an explicit **grain** (such as `px`, `px/2`, or `px^2`), a **measure kind** (such as `axis`, `path`, or a quadrance `quad(F)` in a named grain-typed form `F`), an optional **site** anchor, and a finite **width**. Adding a Euclidean quadrance (`Q_b`) to a taxicab lattice path (`path`) is rejected as `KindMismatch`; adding `px` to `px/2` is rejected as `GrainMismatch` unless you explicitly call `regrain`.
- **No silent overflow or unverified division.** Integer widths grow syntactically (`+` widens by 1 bit, `×` adds widths) and narrowing is an explicit, fallible operation (`Overflow`). Division requires a verified nonzero proof (`NonZero` / `NZ` derivation) or, in modular rings `Z/n`, a multiplied-out inverse witness (`a · u ≡ 1 (mod n)`).
- **No mistaking estimates for exact facts.** Statistical or approximate quantities live in a quarantined type `Est[τ]`. An estimate cannot be compared with exact `=` or coerced to an exact value (`EstimateAsExact`). Comparisons (`le`, `lt`, `eq`) require a certified bound—an explicit rational interval `[lo, hi]` or a registry-sealed half-width (`RegCert`)—and return one of three outcomes: **True**, **False**, or **Undetermined** (via exact, square-root-free squared-rational tests). `Undetermined` never passes a claim.

For the deeper philosophical case—and a line-by-line technical analysis of why Granum is not built on Lean 4's kernel—see [WHY_NOT_LEAN.md](WHY_NOT_LEAN.md).

---

## What Granum Checks Today (`v0.3.1`)

Granum `v0.3.1` ships as a Rust reference library (`granum_kernel`) and a single-claim JSON certificate verifier (`granum_check`).

| Domain | What is verified |
|---|---|
| **Scalars, grains & kinds** | Bounded `Z[w]@g` and `N[w]@g`, free-abelian grains with `regrain`/`divmod`, kinded, site-anchored measures (`axis`, `path`, `quad(F)`, `spread(F)`) on generic `n`-dimensional points `Pt`, grain-typed symmetric forms `Form` identified by a deterministic `FormId`, zero `sqrt`. Combining two values checks **site → kind → grain → width**, in that order. |
| **Exact rational & modular algebra** | 1024-bit `BigInt`-backed reduced rationals (`Rat`), prime fields `F[p]`, composite modular rings `Z/n` with checked inverse witnesses, univariate polynumbers & truncated formal power series (`scomp`, `sinv`). |
| **Symbolic identities & inequalities** | Multivariate rational-function `identity` checks over `Q[vars]` (with `nonzero` derivations and multiplied-out `factorization` certificates), sum-of-squares (`sos` / `sos_multi`) certificates with explicit `assumptions_nonneg` constraint verification and denominator checking, and exhaustive integer-box `grid` checks with first-counterexample reporting. |
| **Rational geometry & chromogeometry** | Blue, red, green, and hyperbolic/projective quadrances and spreads (`Q_b`/`Q_r`/`Q_g`, `s_b`/`s_r`/`s_g`, `q_h`/`S_h`, `sline_*`, `join`) with explicit `NullLine`/`NullPoint` checks. |
| **Sealed finite orders & causal sets** | Certified `Perm[n]`, reflexive `Order[n]` (`POCert`), strict `StrictOrder[n]` (`SPOCert`), `Order2D[n]`, explicit `to_strict`/`to_reflexive`/`conv_pair` round-trips, heights, widths, linear extensions, automorphism certificates, Benincasa–Dowker actions, and Rideout–Sorkin sequential growth. |
| **Bounded processes** | Total step relations `S × I → S × (O + Widen + Halt)`, input preconditions (`PreconditionFails`), inductive and exhaustive invariants (`InvariantFails`), and bounded liveness (`live{within, ...}`). Unbounded liveness is rejected (`UnboundedLiveness`). |
| **Quarantined estimates (`Est[τ]`)** | Three-valued root-free comparisons (`le`, `lt`, `eq`) over intervals and sealed registry estimators (`RegCert`), separating exact invariants from statistical dispersion (such as Bernoulli variance `r(1 − r)`). |

| **Explicit spatial symmetry & transport** | Finite site tables `Space` over `Fin[m]` (`m = 1` is the homogeneous case, with no symmetry assumed by default), sealed `SymCert` (lattice `GL_n(Z)` or rational `GL_n(Q)` with explicit `regrain_factor`, optional stencil preservation and group order), and path-indexed `TransportCert` whose closed loops expose exact discrete holonomy (`is_flat_loop`, `holonomy`). `transport_quad` is the only way to move a quadrance between sites. |
| **Explicit finite abstraction** | Labeled `Plurality` (combining distinct labels without a projection is `UndeclaredAbstraction`), sealed `Projection` `π : Fin[n] → Fin[k]` with recoverable ledgers (fibers kept) or explicitly lossy ledgers (non-empty `dropped` record), `CongruenceCert` for deterministic quotient dynamics (with counterexample `[rep, disagree, input]`), `NondetQuotient` with certified worst-case `Est[Rat]` observable intervals, `CoarsenCert` (weak acyclic / strong congruent), `order_volume_count`, injective `decimate`, `alexandrov_profile`, and `verify_vertex_transitive`. |

The guiding rule of `v0.3` is **No Silent Abstractions**: no symmetry between sites, no transport across sites, and no merging of distinct labeled states is ever assumed. Each must be earned by an explicit, sealed certificate, and anything else fails closed (`UndeclaredSymmetry`, `UndeclaredAbstraction`). See [docs/KERNEL_SPEC_v0.3.md](docs/KERNEL_SPEC_v0.3.md).

The JSON checker accepts three new claim methods, `symmetry`, `transport`, and `abstraction`, described by [schemas/granum_v0.3.schema.json](schemas/granum_v0.3.schema.json).

Every failure maps to one of **25 typed kernel error codes** (plus **21 mandatory `CertificateInvalid` detail tags** with no catch-all tag) or a distinct `FormatError` for malformed claims.

---

## Where Granum Can Be Useful

Granum is designed to be practical even for researchers who do not share a strictly finitist philosophy:

- **Discrete Quantum Gravity & Causal Set Theory:** Exact verification of finite poset combinatorics, Rideout–Sorkin discrete general covariance, Benincasa–Dowker actions, and sequential growth invariants—while enforcing a hard type boundary between exact poset counts and statistical dimension estimators (e.g., Myrheim–Meyer).
- **Verified Scientific Computing & Uncertainty Quantification:** A standalone type discipline (`Est[τ]` + `RegCert` + three-valued root-free comparisons) that prevents statistical dispersion (like variance) from being silently substituted for a certified error bound.
- **Neuro-Symbolic Math & AI Verification Oracles:** Granum strictly separates untrusted search (LLMs, CAS tools, SOS solvers, prime/witness generators) from a fast, deterministic, closed-schema JSON verifier that returns structured failure diagnostics (`CertificateInvalid[ident]`, `KindMismatch[order.R]`, first failing grid point).
- **Exact Discrete Geometry & Quantized Hardware Datapaths:** Floating-point-free rational trigonometry and chromogeometry, plus syntactic bit-width growth that directly models zero-overflow fixed-point and low-bit FPGA/ASIC accumulators.
- **Constructive Foundations & Executable Bounded Arithmetic:** A concrete software testbed for finitary mathematics in the spirit of Skolem's Primitive Recursive Arithmetic (PRA), exploring how much geometry, algebra, and discrete physics can be formalized cleanly without completed infinities.

---

## Quick Start

Requires **Rust 1.85+**. The kernel and library have **zero external crate dependencies**; the claim checker depends only on `serde_json` (for parsing suite JSON), so a first build needs crates.io access or a cached/vendored copy.

```sh
cd rust

# Run all unit, integration, doc-test, and conformance suites
cargo test --release

# Verify strict static lints (no unsafe, no floats, no unchecked arithmetic)
cargo clippy --all-targets -- -D warnings

# Build the single-claim CLI verifier
cargo build --release --bin granum_check
```

### Checking a single claim

`granum_check` reads one JSON claim (v0.2 suites, or a v0.3 `symmetry` / `transport` / `abstraction` claim) from a file or stdin and emits a single-line JSON verdict (`pass`, `reject`, `undetermined`, `skip`, `format_error`, or `internal_error`):

```sh
./target/release/granum_check claim.json
./target/release/granum_check < claim.json
./target/release/granum_check --suite causal claim.json
```

**Exit codes:** `0` judged (`pass`/`reject`/`undetermined`), `2` malformed JSON or schema (`format_error`), `3` unsupported (`skip`), `4` unexpected (`internal_error`). See [docs/USAGE_granum_check.md](docs/USAGE_granum_check.md) for output schema details and worked examples.

---

## Architecture, TCB & Honest Status (`v0.3.1`)

It helps to separate **implementation language** from **object language**: Rust is the fast, memory-safe systems language executing Granum's verifier today, while Granum's long-term goal is a standalone surface syntax and total core language compiling down to this kernel.

### Current Limitations (Prototype Caveats)

1. **JSON certificate interface today.** Human-readable syntax is drafted in [docs/CONSOLE_GRAMMAR.md](docs/CONSOLE_GRAMMAR.md), but a parser is not yet wired up; claims are currently submitted as closed-schema JSON or constructed in Rust.
2. **Runtime enforcement in Rust.** Because `granum_kernel` is currently a Rust library rather than a standalone compiler, widths, grains, and kinds are checked at runtime, and Rust cannot statically prevent downstream user crates from importing floats or writing non-terminating step functions. Every compile-time vs. runtime/convention boundary is audited in [docs/NOT_ENFORCED.md](docs/NOT_ENFORCED.md).
3. **Scalar vs. rational bit ceilings.** `Rat` and symbolic polynomials run on stack-allocated 1024-bit finite `BigInt`s, while kernel `Z[w]`/`N[w]` scalars still cap at `MAX_WIDTH = 128`. Claims exceeding these explicit finite ceilings report `Overflow` or `SKIP` rather than silently truncating.
4. **Closed-menu verifier vs. full foundational language.** `v0.3` verifies concrete finite certificates, polynomial identities, SOS bounds, and bounded processes using built-in registries. A static elaborator for the `fold`-only total core language ([docs/KERNEL_SPEC_v0.1.1.md](docs/KERNEL_SPEC_v0.1.1.md) §2.5) and user-defined inductive structures / quantifier-free induction (§10 Q3) are planned for future milestones.

### Trusted Computing Base (`v0.3.1`)

We measure the full end-to-end TCB of `granum_check`—not just the lowest-level data types:

- **Core kernel primitives (`rust/src/kernel/`):** `4,903` lines (including the zero-dependency 1024-bit `BigInt` module)
- **Exact math & certificate library (`rust/src/library/`):** `5,425` lines (`Rat`, `mpoly`, `chromo`, `symmetry`, `abstraction`, `orders`, `estcmp`, `estreg`, `growth`, `zmod`, `primes`)
- **JSON claim checker, semantic router & CLI (`rust/src/checker/`, `format.rs`, `lib.rs`, `granum_check.rs`):** `7,335` lines (claims are parsed with `serde_json`; the hand-written JSON reader was removed)
- **Total end-to-end `granum_check` TCB:** **`17,663` lines** of `#![forbid(unsafe_code)]`, float-free Rust—plus `serde_json` itself, which now owns JSON parsing (the kernel and library above remain zero-dependency).

---

## Repository Map

```text
.
├── README.md
├── WHY_NOT_LEAN.md                         # Philosophy & technical comparison with Lean 4
├── docs/
│   ├── KERNEL_SPEC_v0.1.1.md               # Core kernel specification
│   ├── KERNEL_SPEC_v0.2_ADDENDUM.md        # v0.2 addendum (A1 paths, Est comparisons)
│   ├── KERNEL_SPEC_v0.3.md                 # v0.3 symmetry, transport & abstraction spec
│   ├── NOT_ENFORCED.md                     # Audit of compile-time vs. runtime enforcement
│   ├── USAGE_granum_check.md               # CLI checker usage & verdict format
│   └── CONSOLE_GRAMMAR.md                  # Draft human-readable console grammar
├── rust/
│   ├── Cargo.toml                          # Zero-dependency `granum_kernel` crate & lints
│   ├── src/kernel/                         # Trusted core primitives (incl. 1024-bit BigInt)
│   ├── src/library/                        # Rationals, polynomials, chromogeometry, symmetry, abstraction, orders, Est
│   ├── src/checker/                        # Unified JSON claim checker & semantic router
│   ├── src/bin/granum_check.rs             # Single-claim CLI verifier
│   └── tests/                              # Conformance & format-rule test wrappers
├── schemas/
│   ├── envelope_and_algebra.schema.json    # Closed v0.2 JSON schema (envelope & algebra)
│   ├── causal.schema.json                  # Closed v0.2 JSON schema (orders & causal sets)
│   └── granum_v0.3.schema.json             # v0.3 symmetry / transport / abstraction claim schema
└── tests/
    ├── wildberger_suite.json               # Algebra & rational geometry conformance suite
    └── causal_sets/causal_set_suite.json   # Finite orders & causal-set conformance suite
```

