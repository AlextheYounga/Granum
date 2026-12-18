# Kernel Specification v0.2: Addendum

Status: draft. Normative once the v0.2 freeze lands. It covers the rulings made in
the room that the v0.1.1 spec text does not contain. The schema files remain
authoritative for field lists; this addendum is authoritative for semantics.

## A1. `expect_detail` path grammar

For every rejection inside `construct`, or at a claim slot, `expect_detail` is

    <path> ": " <free text>

- `<path>` is a dotted path from the claim slot down to the failing argument.
  It has one or more segments matching `[A-Za-z][A-Za-z0-9_]*`. Examples:
  `order.R`, `conv_pair.P`, `order.strict_form`, `construct.to_strict.arg`.
- Checkers compare `<path>` exactly. The text after the colon is non-semantic
  and is never compared. The recommended form is `takes an <Kind>, got a <Kind>`.
- Kind checks run innermost first. The path names the innermost failing layer.
  A wrong kind at the outermost layer fails at the slot and names the slot.

## A2. Comparisons over estimates (three outcomes)

The builtins are `le`, `lt` and `eq`. There is no `ge` or `gt`: they are a format
error, and the migrator rewrites them by swapping the arguments. `est_le` is a
v0.1.1 name that the migrator rewrites to `le`.

**Values.** An exact rational c is an estimate with half-width 0. An `est_value`
r carries a centre r and a certified half-width h, given as `half_width` or
`half_width_sq`, a rational in the value's grain. A variance is not a bound.

**Outcomes.** Each comparison returns one of Holds, Fails or Undetermined. A claim
is satisfied only by Holds. Undetermined is never read as passing.

**The test** (exact, no square roots). For `le(r1, r2)`, let d = r2 - r1 and
a = d^2 - h1^2 - h2^2.
- Holds iff d >= 0, a >= 0, and a^2 >= 4 h1^2 h2^2. This is equivalent to
  d >= h1 + h2.
- Fails iff `lt(r2, r1)` Holds.
- Otherwise the result is Undetermined.

`lt` is the same test with the inequalities strict: d > 0, a > 0, and
a^2 > 4 h1^2 h2^2.

`eq(r1, r2)` Holds iff h1 = h2 = 0 and r1 = r2. It Fails iff `lt` Holds in either
direction. Otherwise it is Undetermined.

With h2 = 0 the test reduces to the one-sided rule: `le(c, r)` checks `r - h` and
`le(r, c)` checks `r + h`. There is one code path for every case.

**Uncertified bounds.** If an estimate's bound comes from a named estimator whose
registry entry declares no certified half-width, any comparison on it yields
`EstimateAsExact`.

## A3. Pending after the freeze

- The bernoulli registry entry is to declare `half_width_sq`. Until then its bound
  is uncertified (A2).

## A4. Clarifications (2026-10-24, 15:14)

A4.1 Fail rules, stated both ways. `le(r1, r2)` Fails iff `lt(r2, r1)` Holds. `lt(r1, r2)` Fails iff `le(r2, r1)` Holds. Example: `lt(1/2, 1/2)` with exact values Fails.

A4.2 Bound forms. A bound is one of `half_width` h, `half_width_sq` h², or an interval [lo, hi]. `half_width` is converted exactly to `half_width_sq`. An interval is converted to centre (lo+hi)/2 and half-width (hi−lo)/2. The reported estimate r is not used as the centre, because only the interval is certified.

A4.3 Certification. Only the registry certifies a bound. A bound written in a claim is not a certificate.

A4.4 Arity. A comparison builtin called with the wrong number of arguments is a format error, the same as `ge`/`gt`.

A4.5 Tags. `undetermined` joins the detail tags in spec 4.2. The reject tag for an Undetermined comparison is `EstimateAsExact[undetermined]`, as the suite expects. A comparison that is certified false but claimed true stays an ordinary CheckFailed in v0.2, with no new error code.

A4.6 Path scope (A1), corrected 15:30. Paths are rooted at `construct.…` exactly as A1 writes them; the earlier "rooted at the claim slot" wording was an error. In v0.2 only KindMismatch carries a path in `expect_detail`. CertificateInvalid and other non-mismatch rejections inside `construct` keep the bare tag (for example `CertificateInvalid[perm]`). Paths for those are deferred to v0.3.

A4.7 Registry form. In v0.2 the estimator registry may be a fixed table in each checker. Its only entry is bernoulli, which is uncertified (no half-width). A machine-readable registry file comes in v0.3, together with the bernoulli `half_width_sq` entry (A3).
