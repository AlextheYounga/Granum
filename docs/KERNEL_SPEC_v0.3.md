# Kernel Specification v0.3: Explicit Symmetry, Transport, and Finite Abstraction

Status: implemented by `granum_kernel` v0.3. This document summarizes the v0.3
additions on top of `KERNEL_SPEC_v0.1.1.md` and `KERNEL_SPEC_v0.2_ADDENDUM.md`.
`schemas/granum_v0.3.schema.json` is authoritative for the JSON field lists of the
new claim methods; this document is authoritative for their semantics.

## 1. Thesis: No Silent Abstractions

Every abstraction in Granum must be declared and sealed:

- **No silent symmetry.** Two sites of a space are never interchangeable unless a
  sealed `SymCert` or `TransportCert` says so. Measures carry a site anchor, and
  combining measures anchored at different sites fails with `UndeclaredSymmetry`.
- **No silent transport.** Moving a measure from one site to another is possible
  only through `TransportCert::transport_quad`, along an explicit path. Closed
  paths expose their exact discrete holonomy; flatness is never assumed.
- **No silent merging.** Distinct labeled states of a `Plurality` are never
  combined or counted unless an explicit `Projection` is applied, and a lossy
  projection must record what it dropped. Violations fail with
  `UndeclaredAbstraction`.

No rotational isotropy, translational homogeneity, or equiprobable quotient is a
default. A homogeneous space is simply a space with one site.

## 2. Kernel / library split

- **Kernel** (`src/kernel/`): `SiteId`, `FormId`, `Kind`, `Grain`, site-anchored
  `Z`, generic points `Pt`, grain-typed forms `Form`, `Plurality`, `Projection`,
  and the recoverable/lossy ledgers. Also the error codes
  `UndeclaredSymmetry` and `UndeclaredAbstraction` and the detail tags
  `sym-form`, `sym-stencil`, `sym-transport`, `congruence`, `coarsen-order`.
- **Library** (`src/library/`): `symmetry.rs` (`QtyRat`, `GrainMatrix`, `Space`,
  `SymCert`, `TransportCert`, geometry presets) and `abstraction.rs`
  (`FiniteMachine`, `CongruenceCert`, `NondetQuotient`, `CoarsenCert`,
  `order_volume_count`, `decimate`, `alexandrov_profile`,
  `verify_vertex_transitive`).
- **Checker** (`src/checker/v03.rs`): JSON claims with methods `symmetry`,
  `transport`, `abstraction`.

## 3. Sites, forms, and kinds

- `SiteId(usize)` indexes a site table `Fin[m]`. `SiteId::HOMOGENEOUS = SiteId(0)`.
- `FormId` is a deterministic SHA-256 digest of a normalized grain-typed form
  (optional tag, axis grains, target grain, entries), computed by a
  zero-dependency SHA-256 implementation, so it is stable across runs.
- `Kind` is `None | Axis(i) | Path | Quad(FormId) | Spread(FormId)`. Site anchors
  are stored separately on each value (`Z::site()`, `QtyRat::site()`).
- `Pt`: a point at a site with per-axis grains. Coordinates are unkinded.
  `axis(i, a, b)`, `path(a, b)`, and `Form::quad(a, b)` require `a` and `b` at
  the same site (`UndeclaredSymmetry` otherwise). `path` additionally requires one
  uniform axis grain.
- `Form`: a sealed symmetric integer bilinear form whose nonzero entry `(i, j)`
  carries grain `g_Q / (u_i · u_j)`; zero entries adopt that slot grain.
  `Form::quad_vec` / `quad` return `Z` with kind `Quad(form.id())`, grain `g_Q`,
  and the point's site. Unit entries (`-1`, `1`) act through `Z::tern_mul`, so a
  `BLUE`/`RED`/`GREEN` quadrance of `Z[w]` coordinates keeps width `2w + 3`.

## 4. Global precedence

When two values are combined (`+`, `−`, equality), checks run in this order:

1. **site**: both anchored and different → `UndeclaredSymmetry`
2. **kind**: different kinds → `KindMismatch`
3. **grain**: different grains → `GrainMismatch`
4. **width**: range/width limits → `WidthMismatch` / `Overflow`

Multiplication drops the kind to `None` but keeps the site, and still refuses
two different sites (`UndeclaredSymmetry`). The same precedence applies to
kinded rationals `QtyRat` (so `s_b + s_r` is `KindMismatch`).

## 5. Symmetry and transport

- `GrainMatrix`: a rational matrix mapping column-axis grains to row-axis grains;
  nonzero entry `(i, j)` carries grain `row_i / col_j`. Determinants are exact.
- `Space`: a non-empty site table; each site has a `Form` and an optional finite
  stencil of step vectors.
- `SymCert::verify(space, site, lattice_only, generators, expect_group_order)`:
  every generator must be non-singular, preserve the site form
  (`Rᵀ M R = M`, tag `sym-form`), and preserve the stencil if present
  (`sym-stencil`). Lattice mode also requires integer entries and `|det| = 1`.
  Rational mode records `regrain_factor`, the LCM of generator denominators
  needed to realize the generators on an integer lattice. An expected group order
  is checked by closing the generated subgroup (cap 4096).
- `TransportCert::verify(space, edges)`: edges must form a contiguous path; each
  edge map must be non-singular and satisfy `Tᵀ M(to) T = M(from)`
  (`sym-transport`), and map stencils bijectively when both ends declare one.
  `holonomy()` requires a closed loop and returns the composed map;
  `is_flat_loop()` is true iff that map is the identity.
  `transport_quad(q)` retags a quadrance from the start site/form to the end
  site/form; a wrong site is `UndeclaredSymmetry`, a wrong form is `KindMismatch`.

## 6. Finite abstraction

- `Plurality`: distinct labeled states. `combine_without_projection` always fails
  with `UndeclaredAbstraction`.
- `Projection`: a total map `π : Fin[n] → Fin[k]`, `k ≥ 1`. `Projection::count(n)`
  is the collapse to one class. `classify_recoverable` keeps counts and exact
  fibers; `classify_lossy(w, dropped)` keeps counts and a non-empty `dropped`
  description (empty → `UndeclaredAbstraction`).
- `CongruenceCert::verify(machine, π)`: checks `π(a) = π(b) ⇒ π(δ(a, i)) = π(δ(b, i))`.
  Failure is `CertificateInvalid[congruence]` with deterministic counterexample
  `[rep, disagree, input]`.
- `NondetQuotient`: exact set-valued quotient transitions for any projection.
  `observable_interval` returns an `Est[Rat]` whose bound is the interval
  `[min, max]` of the observable over all microstates in the active fibers; no
  distribution is assumed.
- `CoarsenCert::verify(order, π, mode)`: `WeakAcyclic` requires the induced
  quotient relation to be acyclic; `StrongCongruent` additionally requires every
  cross-fiber pair to agree. Failure is `CertificateInvalid[coarsen-order]`.
- `order_volume_count`: fiber sizes as an `MSet`. `decimate(order, inclusion)`:
  the induced sub-order on an injective list of events.
- `alexandrov_profile(order, x)`: `(past_profile, future_profile)`, where entry
  `m` counts related elements whose open interval with `x` has size `m`.
- `verify_vertex_transitive(adjacency, generators)`: generators must be
  permutations preserving adjacency, and the orbit of vertex 0 must be the whole
  vertex set.

## 7. JSON claims

| method | required fields | checks |
|---|---|---|
| `symmetry` | `space`, `site`, `kind` (`lattice`/`rational`), `generators` | `SymCert`; optional `expect.group_order`, `expect.regrain_factor` |
| `transport` | `space`, `edges` | `TransportCert`; optional `expect.flat_loop`, `expect.holonomy` |
| `abstraction` | `target` (`projection` when the target needs one) | congruence, nondet quotient, coarsen order (incl. `volume_only`, `decimate`), `alexandrov_profile`, `vertex_transitive` |

A `reject` wrapper with `expect_error` (and optional `expect_detail`) passes
iff the inner v0.3 claim raises that error. Unknown fields and malformed
rationals are `format_error`. Form matrix entries (`form.M`) are grained
integers.
