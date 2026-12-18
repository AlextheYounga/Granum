# Granum (`granum_kernel`)

`granum_kernel` is a finite, exact kernel for Granum (base-unit mathematics), written in Rust. It is pinned to `KERNEL_SPEC_v0.1.1.md`.

- There are no floats, reals or infinite objects. The crate uses `#![forbid(unsafe_code)]` and strict clippy.
- Every value has a width, a grain and a kind. Widths follow the spec's conservative rules, and narrowing is explicit. Overflow is an error and never wraps.
- Functions are total. They fail with a `KernelError` carrying one of the 23 `ErrorCode`s; `CertificateInvalid` also carries one of 16 detail tags. Suite-format problems are reported separately as a `FormatError`.

Layout:
- `src/kernel/` (trusted): scalar, grain, finset, multiset, relation, order (Perm, Order, StrictOrder, Order2D, conv_pair), fp, measure, process, estimate, error.
- `src/library/`: rat, zmod (Z/n with inverse witnesses), chromo, poly, mpoly (identity / sos / grid checkers and nonzero derivations), orders, growth (sequential growth of causal sets).
- `src/format.rs`: `FormatError`.
- `tests/suite.rs` and `tests/causal.rs`: independent runners for `tests/wildberger_suite.json` and `tests/causal_sets/causal_set_suite.json`. They use only this crate's code, not the Python checkers.
- `schema_v0.1.1.json`: the v0.1.1 closed objects, as a JSON Schema (hand-written).

```sh
cargo test --release
cargo clippy --all-targets
./run_conformance.sh   # verifies input hashes, then runs v0.1, v0.1.1 r1/r2 and the r0 copy
```

Environment variables: `GRANUM_SPEC=0.1` switches to v0.1 rules; `GRANUM_SPEC=0.2` adds the v0.2-only format rules (see `docs/NOT_ENFORCED.md`). `WILDBERGER_SUITE` and `CAUSAL_SUITE` override the suite paths.

`NOT_ENFORCED.md` lists the rules Rust cannot enforce statically and how this crate handles each one.

## granum_check (one claim, one line of JSON)

`cargo build --release` also builds `target/release/granum_check`. It judges a single suite entry, read from stdin or from `argv[1]`, with v0.2 semantics, using the harness's own code path. It prints one line: `{"verdict":"pass|reject|undetermined|skip|format_error","tag":…,"path":…,"reason":…,"matches_expected":…,"kernel":"granum v0.2"}`. Exit codes: 0 judged, 2 format error, 3 skip. See `USAGE_granum_check.md` for the full format and examples.
