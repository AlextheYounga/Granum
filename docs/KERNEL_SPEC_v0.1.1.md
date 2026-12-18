# Explicit-Grain Mathematics: Kernel Specification v0

## Changelog: v0.1 → v0.1.1

1. **Bounded liveness field form** (§4.1, §5.3): `live{within, zero | predicate, starts, inputs, states_k_max?}`. `inputs` is `"all"`, `"exists"` or `{policy: name}`. For `"all"` and `"exists"` the process must declare a finite input set per state, so the check is a finite tree search. The causal-sets fields map over as `psi` → `zero` or `predicate`, `B` → `within`, `policy` → `inputs.policy`, and `states_k_max` is kept.
2. **Closed schema, narrowed** (§4.1): an unknown field is a format error only in the objects whose field list the spec gives in full: `live`; `live.starts`; `live.inputs` (the `{policy}` form); `input_set`; an inline invariant `{predicate, name, over}`; `predicate` `{zero, nonzero, member, holds}`; `certificate.exhaustive` (both shapes) and its `expect`; each `certificate.factorization` item `{of, c, factors}`; and `certificate.uses_hypotheses` (a list of strings). Every other object is open in v0.1.1. v0.2 closes the whole entry schema through a machine-readable schema file co-written by both suite owners.
3. **Entry metadata** (§4.1): `id`, `area`, `title`, `source`, `verification` and `features` are non-semantic.
4. **Registry:** `newborn_is_post(R)` added to the `holds` registry (approved).
5. **Appendix A:** fields used by suites but not yet in the spec (v0.2 work).

Status: draft v0, 2026-10-23. Scope: the trusted kernel shared by (A) the Rust library and (B) a possible new language.
Conformance: an implementation conforms if it passes the shared suite `tests/` (`build_suite.py` → `wildberger_suite.json`, checked by `verify.py`). Names of operations, methods and error codes below follow that suite. Items marked **[suite+]** are new to this spec and still need suite entries.

---

## 1. Purpose and non-goals

**Purpose.** This is a small, exact, finitist kernel for stating and checking mathematics in which
every value has a declared base unit (*grain*) and a declared bound (*width*). Claims are checked by finite computation. The kernel covers rational trigonometry and chromogeometry, polynumbers and algebraic calculus, box (multiset) arithmetic, truncated series (hyper-Catalan), finite orders and causal sets, and total processes.

**Logical strength.** Roughly PRA plus bounded arithmetic. Every function is primitive recursive over finite types. Every quantifier is bounded. Every claim is a decidable statement with a certificate that the checker verifies in finite time.

**Non-goals.** The kernel has no real numbers, limits, completed infinite sets, floating point, general proof search, tactics, classical choice or unbounded quantifiers. It is not a computer algebra system: the checker verifies certificates and does not look for them. Symmetry and statistics are not kernel concepts. They belong to models (§6).

---

## 2. Core types

### 2.1 Grains, widths, kinds

```
u     ::= unit name (px, tick, elt, ...)            declared once per model
g     ::= 1 | u | g·g | g^-1 | g/d                   grain: free abelian group on unit names, times a scale 1/d (d ∈ N, d ≥ 1)
w     ::= nat | w+w | max(w,w) | clog2(n)            width expression; evaluated to a literal at elaboration
k     ::= axis | path | quad_b | quad_r | quad_g | quad_M | spread_c | none     length/measure kind
```

Grains are normalised (exponents collected, scale reduced). Two types are equal only if their carriers, widths, grains and kinds are all syntactically equal after normalisation. **No implicit conversion exists between any two distinct types.**

Width semantics, which the suite's `QDomain`/`FpDomain` already use:

| carrier | width-w range |
|---|---|
| `N[w]` | 0 … 2^w − 1 |
| `Z[w]` | −(2^(w−1)−1) … 2^(w−1)−1 (symmetric, so negation is total) |
| `F[p]` | canonical residues 0 … p−1. The declared width must satisfy p−1 < 2^w, else `Overflow` |

**Rationals are a library type, not a kernel type.** `Rat[w]@g` is a reduced pair `(n : Z[w]@g, d : NZ(N[w−1]))`, d ≥ 1 (suite: `grain: "Q", width: w`). It is built from kernel integers, and every denominator must pass the divisor rule of §3.3. Spreads and other dimensionless ratios are `Rat` values.

**Z/n is a library type, not a kernel type** (as `Rat`). `Zmod[n]` holds canonical residues 0 … n−1 (suite: `grain: "Zmod", n: n, width: w`). For composite n it has zero divisors, so only the unit rule of §3.3 justifies division.

### 2.2 Type grammar

```
τ ::= Bool | Fin[n] | Tern                                  Tern = {−1,0,1}
    | N[w]@g | Z[w]@g | F[p]                               scalars;  Fx[d,w]@u ≡ Z[w]@(u/d)  (fixed grain 1/d)
    | Len<k>[w]@g                                           kinded measure (axis count, path count, quadrance, spread)
    | NZ(τ)                                                 nonzero-witnessed scalar (refinement; §3.3)
    | Vec[n,τ] | Pt[n,τ] | Line[τ] | PPt[n,τ]               vectors, affine points, proportions <a:b:c>, projective points
    | Poly[τ,D]                                             polynumber, degree ≤ D, coeffs low→high (suite: `poly`, `padd`, …)
    | Ser[τ,N]                                              series truncated below degree N (suite: `strunc`, `scomp`, `sinv`)
    | Maxel[τ,r,c]                                          sparse r×c matrix = multiset of grid points with signed multiplicity
    | Set[n] | MSet[n,w] | Box[w]                           subset of Fin[n]; multiplicity vector; nested box/anti-box (MF227–238)
    | Perm[n] | Rel[n] | Order[n] | StrictOrder[n] | Order2D[n]   built relational types (§2.4)
    | Count[w]                                              exact count (a result of finite enumeration)
    | Est[τ]                                                estimate (§6.2); never an exact type
    | Cert[φ]                                               a checked certificate of the closed claim φ
    | τ × τ | τ + τ | Opt[τ]                                finite products and sums
    | Fn[τ → τ]                                             total function (§2.5)
    | Proc[S, I, O]                                         process (§5)
```

Every type has a finite value set, and the size of that set is computable from the type. `Rat[w]@g` below is the library type of §2.1; the kernel sees only its integer pair.

### 2.3 Typing judgements

`Γ ⊢ e : τ` is the typing judgement. `Γ ⊢ e ≠ 0` is a nonzero judgement and produces an `NZ` (§3.3). `Γ ⊢ c : Cert[φ]` means the checker has accepted certificate `c` for φ. Contexts contain variable types, declared nonzero hypotheses and accepted certificates. Elaboration computes every width expression to a literal, so the checker sees only literal widths.

### 2.4 Relations and orders (built, not primitive)

```
Rel[n]      = n×n bit matrix                                  R[i][j] = 1 ⇔ i R j
Perm[n]     = { σ : Vec[n, Fin[n]] , PermCert(σ) }            PermCert: no repeated entry (n-bit seen-set)
Order[n]    = { R : Rel[n] , POCert(R) }                      sealed; constructed only by `order(R)`
POCert(R)   = refl: ∀i<n. R[i][i]
              antisym: ∀i,j<n. i≠j → ¬(R[i][j] ∧ R[j][i])
              trans: ∀i,j,k<n. R[i][j] ∧ R[j][k] → R[i][k]     (n³ bit tests, all bounded)
StrictOrder[n] = { R : Rel[n] , SPOCert(R) }                 sealed; constructed only by `strict_order(R)`
SPOCert(R) = irrefl: ∀i<n. ¬R[i][i]
              trans: as in POCert                              (asymmetry follows from irrefl ∧ trans)
Order2D[n]  = { (σ,τ) : Perm[n]² } with  R(i,j) = σ(i) ≤ σ(j) ∧ τ(i) ≤ τ(j);  to_order : Order2D[n] → Order[n] runs POCert
to_strict    : Order[n] → StrictOrder[n]       remove the diagonal
to_reflexive : StrictOrder[n] → Order[n]       add the diagonal
```

The certificate is checked once, when the value is constructed, and is then carried in the type. Every function that consumes `Order[n]` may assume the three properties. `Order[n]` (≤) and `StrictOrder[n]` (<) are distinct kinds. The two conversions are explicit and never implicit. They are total on a finite carrier and cannot fail: `to_reflexive(to_strict(P)) = P` and `to_strict(to_reflexive(S)) = S` hold by construction. When P and S are supplied separately, the checked claim `conv_pair(P, S)` asserts that they are conversions of each other: S = P minus the diagonal and P = S plus the diagonal. It fails with `CertificateInvalid[roundtrip]`. `roundtrip` applies only to `conv_pair` claims. Using a `Rel[n]` without an order certificate where an order is required raises **UncertifiedOrder**.

### 2.5 Functions

```
e ::= x | literal | op(e,…) | let x = e in e | if e then e else e | match e { finite cases }
    | fold i in 0..n with acc = e0 do e        n : N[w] or a literal, so the bound is finite
    | f(e,…)                                    f defined earlier; no recursion of any kind
```

Primitive recursion is `fold` with a bound taken from a finite type. The kernel has no `while`, no `loop` and no self-reference. A function that passes elaboration is therefore total and terminating. Its running time is bounded by a computable function of its input types.

---

## 3. Operations and width rules

`m = max(w1,w2)`. Every operand must have the same grain `g`, except in `×` and `/`, where grains multiply or divide. Results never wrap.

### 3.1 Scalars

| operation | operand types | result type |
|---|---|---|
| `a + b`, `a − b` | `Z[w1]@g`, `Z[w2]@g` | `Z[m+1]@g` |
| `a + b` | `N[w1]@g`, `N[w2]@g` | `N[m+1]@g` |
| `a − b` | `N[w1]@g`, `N[w2]@g` | `Z[m+1]@g` (no monus) |
| `−a` | `Z[w]@g` | `Z[w]@g` |
| `a × b` | `Z[w1]@g1`, `Z[w2]@g2` | `Z[w1+w2]@(g1·g2)` (N similarly) |
| `t × a` | `Tern`, `Z[w]@g` | `Z[w]@g` |
| `a ^ k` (k a literal) | `Z[w]@g` | `Z[k·w]@g^k` |
| `a + b`, `a − b`, `a × b` (library) | `Rat[w1]@g`, `Rat[w2]@g` | `Rat[w1+w2]@…` (reduction never widens) |
| `a / b` (library) | `Rat[w1]@g1`, `NZ(Rat[w2]@g2)` | `Rat[w1+w2]@(g1/g2)`. Z operands are promoted explicitly by `frac(a)` |
| `+ − × /` | `F[p]` (`/` needs `NZ(F[p])`) | `F[p]` |
| `a < b`, `a ≤ b`, `a = b` | same type (`<` not on `F[p]`) | `Bool` |
| `regrain[m](a)` | `Z[w]@(u/d)` | `Z[w+clog2(m+1)]@(u/(d·m))` (exact: k ↦ k·m) |
| `divmod[m](a)` | `Z[w]@(u/(d·m))` | `Z[w]@(u/d) × Z[clog2(m)+1]@(u/(d·m))` (explicit coarsening) |
| `narrow[w'](a)` | `T[w]` | `T[w'] + Overflow` (explicit event) |
| `frac(a)` (library) | `Z[w]@g` | `Rat[w]@g` (denominator 1) |
| `nz?(a)` | `T` | `Opt[NZ(T)]` |

**Tighter widths.** The rules above are conservative and frozen. A width tighter than the inferred one is accepted only with a certified `order` claim that the value fits `T[w']`. Then `narrow[w']` is total and raises no `Overflow`. Without the claim, `narrow` returns `T[w'] + Overflow` as above.

**Closed-width blocks.** `within w { e }` elaborates every intermediate result to `narrow[w](…)`. The first failure halts the evaluation of `e` with `Overflow`. This is the suite's single-domain mode (`domain: {grain, width}`). It is sugar: the kernel only knows `narrow`.

### 3.2 Kinded measures (different lengths are different types)

| operation | result type | notes |
|---|---|---|
| `axis_i(A,B)` for `Pt[n,Z[w]@u]` | `Len<axis>[w+1]@u` | signed step count along axis i |
| `path(A,B)` | `Len<path>[w+1+clog2 n]@u` | taxicab lattice-path count Σ|dᵢ| |
| `Q_b(A,B)` for `Pt[2,Z[w]@u]` | `Len<quad_b>[2w+3]@u²` | dx²+dy² |
| `Q_r(A,B)` | `Len<quad_r>[2w+3]@u²` | dx²−dy² |
| `Q_g(A,B)` | `Len<quad_g>[2w+3]@u²` | 2·dx·dy |
| `qm(M,A,B)` | `Len<quad_M>[…]@u²` | general symmetric form M (suite `qm`, `dotm`) |
| `dot_c(u,v)`, c ∈ {b,r,g,h} | `Z[2w+1]@u²` | unkinded bilinear form value |
| `s_c(u,v)` for `Vec[2,Z[w]@u]` | `Len<spread_c>[4w+3]@1` | 1 − dot_c(u,v)²/(dot_c(u,u)·dot_c(v,v)). Obligations `NZ(dot_c(u,u))`, `NZ(dot_c(v,v))`, else **NullLine** |
| `sline_c(l1,l2)` for `Line[Z[w]]` | `Len<spread_c>[4w+2]@1` | Chromogeometry Thm 7 closed forms. Nonzero denominator, else **NullLine** |
| `q_h(a1,a2)`, `S_h(L1,L2)` on `PPt[3,·]` | `Rat` | projective quadrance and spread. Obligation `NZ(dot_h(a,a))`, else **NullPoint** / **NullLine** |
| `join(a1,a2)` | `PPt[3,Z[2w+1]]` | cross product J |
| `det2(u,v)` | `Z[2w+1]@u²` | |

Rules: `+`, `−` and `≤` exist only within one kind. The product of two kinded values drops the kind, so `Q×Q : Z@u⁴`; this is how the Triple quad formula is typed. Mixing kinds gives **KindMismatch** [suite+]. Integer square root or root extraction is not provided for any measure, so no operation turns a `quad` into an `axis` or `path`.

### 3.3 Nonzero discipline (division by zero is a type error)

**Divisor rule (general form).** `a / b` needs `b` to be a certified unit: an inverse witness `u` with `b·u = 1`, checked by multiplying out (in Z/n: `b·u ≡ 1 (mod n)`). The witness may be computed by the checker (e.g. extended gcd) or supplied; only the multiply-out check is trusted. A nonzero F_p element (`u = b^(p−2)`) and a nonzero rational denominator (`u = d/n` for `b = n/d`) are the special cases: in a field every nonzero element is a unit, so there `NZ(T)` suffices.

`/` on Q, F_p and polynomial rings over them accepts only `NZ(T)` divisors. The judgement `Γ ⊢ e ≠ 0` is derived by the following rules:
1. `e` is a closed term whose value the elaborator computes to a nonzero value.
2. `e` is a declared hypothesis `nonzero: [e]` of the current claim. The checker also verifies that the polynomial is not identically zero.
3. `e = e1·e2` or `e = e1^k`, where each factor has a derivation.
4. `e` comes from the `Some` branch of `nz?(·)`.
5. `e` is covered by a positivity certificate (§4, `sos` with a positive constant term).
6. `e` is a factor of a declared nonzero expression `h`, with a factorization `h = c·e·e2·…·ek`. Factoring is untrusted search: the checker may compute the factorization itself or take one supplied by the entry (`certificate.factorization`, §4.1), and either way it trusts only the exact multiply-out check. The rule holds only in integral domains (Z, Q, F_p and polynomial rings over them), where a product is nonzero only if every factor is. It fails in Z/n for composite n: `2·3 = 0` in Z/6, so neither factor of a nonzero-looking product is justified (suite RJ-44).

If no derivation exists, the program is rejected at elaboration with **DivisionByZero** (or with the more specific **NullLine** or **NullPoint**). The program never starts with a division it cannot justify.

### 3.4 Polynumbers, series, maxels, multisets, boxes

Let `L(n) = clog2(n+1)`.

| operation | result type |
|---|---|
| `padd(p,q)`: `Poly[Z[w1],D1]`, `Poly[Z[w2],D2]` | `Poly[Z[m+1], max(D1,D2)]` |
| `pmul(p,q)` | `Poly[Z[w1+w2+L(min(D1,D2))], D1+D2]` |
| `pscale(c,p)` | `Poly[Z[wc+wp], D]` |
| `peval(p,x)`: x : `Z[v]` | `Z[w + D·v + L(D)]` |
| `pcomp(p,q)` | `Poly[…, D1·D2]`. Width is computed by unfolding Horner with the rules above |
| `psubd(p,k)`: coefficient of β^k in p(α+β) | `Poly[Z[w+D], D−k]` (binom(n,k) < 2^D) |
| `pderiv(p) = psubd(p,1)`, `ptaylor(p)` | as `psubd` |
| `strunc(p,N)` | `Ser[τ,N]` |
| `scomp(p,q,N)` | `Ser[τ',N]`. Requires q₀ = 0, else **NotGrounded** |
| `sinv(p,N)` | `Ser[Rat[…],N]`. Requires p₀ = 0 and `NZ(p₁)`, else **NoCompositionalInverse** |
| `M + M'` on `Maxel[Z[w],r,c]` | `Maxel[Z[m+1],r,c]` (union of grid points with multiplicities) |
| `M · M'`: `Maxel[Z[w1],r,s]`, `Maxel[Z[w2],s,c]` | `Maxel[Z[w1+w2+L(s)],r,c]` (point product (i,j)(j',l) = δ_jj′(i,l)) |
| `M · x`: `Maxel[Tern,r,s]`, `Vec[s,Z[w]]` | `Vec[r, Z[w+clog2(s)]]` |
| `A ∪ B`, `A ∩ B`, `A \ B`, `∁A` on `Set[n]` | `Set[n]`. `|A| : Count[L(n)]` |
| `A ⊎ B` on `MSet[n,w]` | `MSet[n,w+1]`. `size : Count[w+clog2 n]` |
| `a + b` (dump contents), `a × b` (multiset of pairwise sums), `caret(a,b)` (multiset of pairwise products) on `Box[w]` | `Box[w]`. Canonical form: annihilate x with anti-x in the same box, then sort. Multiplicity > 2^w−1 gives **Overflow**. `−` and `/` give **NotInGrain** |
| `R∘S`, `Rᵀ`, `R∪S`, `R∩S`, `closure(R)` (Warshall, n³) on `Rel[n]` | `Rel[n]` |
| `height(P)`, the longest chain, on `Order[n]` | `Count[L(n)]` (exact; DP along a linear extension) |

The coefficient carrier may be `Z`, `Rat` or `F[p]`. For `F[p]` widths do not grow.

---

## 4. Claims, certificates, and the trusted checker

### 4.1 Claim forms

```
claim ID : φ  by  METHOD { fields }
METHOD ::= compute | identity | sos | sos_multi | grid | order | conv_pair | process | mset | reject | all
```

| method | φ | certificate fields | check |
|---|---|---|---|
| `compute` | `e = v` for closed `e` | `domain`, `inputs`, `let`, `expect` | evaluate exactly and compare canonical values |
| `identity` | `L ≡ R` (rational functions) | `vars`, `let`, `nonzero`, `claims`, optional `field_p`, optional `truncate{weights,below}` | normalise `L−R` (below) |
| `sos` | `f ≥ 0` (on `{g_j ≥ 0}`) | `multiplier m`, optional `multiplier_sos`, `squares [(c_i,s_i)]`, `constraints [(g_j, squares_j)]`, `certificate.uses_hypotheses` (required if m has no constant term) | `m·f − Σc_i s_i² − Σ g_j σ_j ≡ 0`, every `c_i > 0`, `m ≢ 0` and m an SOS |
| `grid` | `∀x ∈ ∏[lo_i,hi_i]. f(x) ≥ 0` | `ranges`, `skip_if_zero`, `expect{checked,skipped}` | exhaustive; every point passes and the declared counts match, else CertificateInvalid[grid] |
| `order` [suite+] | `R` is a partial order (or strict order); or `e` fits `T[w']` | `R` or `perm2d`, optional `strict`, optional `strict_form`; or `e`, `w'` | POCert or SPOCert (§2.4); or a bound check |
| `conv_pair` [suite+] | `S = P − Δ ∧ P = S ∪ Δ` | `P : Order[n]`, `S : StrictOrder[n]` | n² bit tests, else CertificateInvalid[roundtrip] (§2.4) |
| `process` | invariant or bounded run (§5) | `state`, optional `input`, `init`, `step`, optional `pre_zero`, `conserved` or `invariant`, `certificate{inductive, pre_multipliers}`, `run{steps, inputs, expect_states}`, optional `live{within, zero, starts}` | §5.3 |
| `mset` | box equalities | `inputs`, `let`, `equal`, `expect` | canonicalise, then compare |
| `reject` | "`inner` fails with code E" | `inner`, `expect_error`, optional `expect_at_step`, `expect_detail`, `expect_counterexample` | run `inner`; pass iff it raises exactly E (and the step, detail and counterexample, if given) |

**Suite field names** (meanings as used by `tests/verify.py`):
- **Closed schema (v0.1.1, narrowed).** These objects have their field list given in full, so an unknown field in one of them is a format error (the suites' `FormatError`), not a kernel error code, and never a pass: `live`; `live.starts`; `live.inputs` (the `{policy}` form); `input_set`; an inline invariant `{predicate, name, over}`; `predicate` `{zero, nonzero, member, holds}`; `certificate.exhaustive` (both shapes) and its `expect`; each `certificate.factorization` item `{of, c, factors}`; and `certificate.uses_hypotheses` (a list of strings). Every other object is open in v0.1.1: unknown fields there are allowed and their meaning is set by the suite (see Appendix A). v0.2 makes the whole entry schema closed, through a machine-readable schema file that both suite owners co-write.
- **Entry metadata.** `id`, `area`, `title`, `source`, `verification` and `features` are non-semantic: they identify and describe an entry, and no checker may let them affect any result (pass, fail, error code, detail or count).
- `order.perm2d = [σ, τ]`: gives R as the 2D order `R(i,j) = σ(i) ≤ σ(j) ∧ τ(i) ≤ τ(j)`. PermCert is checked on σ and τ first (`CertificateInvalid[perm]`), then POCert.
- `order.strict_form = S`: a claimed `to_strict(P)` for a reflexive P. It is the `conv_pair(P, S)` claim (§2.4) and fails with `CertificateInvalid[roundtrip]`.
- `process.input`: the input variables. `process.pre_zero`: a list of expressions in state and input that must all be 0 for each input (the precondition, §5.1). A violation is **PreconditionFails** at that step.
- `process.certificate.pre_multipliers = [(m_j, pz_j)]`: the inductive identity holds modulo the precondition. The checker verifies `c(step(s)) − c(s) − Σ m_j·pz_j ≡ 0`, where each `pz_j` is a `pre_zero` expression.
- `process.run.inputs`: one input assignment per step, so its length equals `run.steps`.
- `process.invariant`: a single invariant or a list of them; a list means all must hold. Each invariant is either a string `"e"`, meaning `e = 0` (polynomial form), or an inline predicate `{"predicate": {"zero": [e…], "nonzero": [e…], "member": [[v…]…], "holds": [call…]}, "name": "W", "over": "step"}`. The predicate is the conjunction of its parts: every `zero` expression is 0, every `nonzero` expression is not 0, the state tuple (in `state` order) is one of the `member` tuples, and every `holds` call to a built-in predicate (registry below) is true. Each part is optional. `name` is an optional label with no semantics. A bare `{"zero": "e"}` object is not a spec form: use `"e"` or `predicate.zero`.
- `over`: without it, a predicate is a one-state invariant, checked on every reachable state (in a run, after every step; in `exhaustive`, on every enumerated state and every successor). With `"over": "step"` it is a two-state predicate, checked on every transition (s → s′) and skipped at `init`. It may refer to the previous state; the suite names the previous relation `R_prev` (the current one is `R`).
- `holds` registry. The list is closed: each implementation implements these independently, and an unknown name is a suite-format error, never a pass. State names available (causal-set growth): `R` (current relation), `R_prev` (previous relation, `over: step` only), `P` (R sealed as an `Order`, when it is one), `ea`, `eb`, `k`.

  | predicate | true iff |
  |---|---|
  | `rel_is_order(R)` | R passes POCert (reflexive, antisymmetric, transitive) |
  | `top_maximal(R)` | the newest element n−1 is below no other element (n = 0 counts as true) |
  | `pasts_unchanged(R_prev, R)` | R has at least as many elements as R_prev, and every old element keeps exactly its old past: no old relation changes and no new element enters an old past |
  | `natural_rel(R)` | the labelling is natural: i < j for every strict pair i R j |
  | `newborn_is_post(R)` | the newest element n−1 is above every other element (a post); false when n = 0. Added in v0.1.1 for the liveness mapping (approved) |

- `process.certificate.exhaustive`: always an object, never a bare integer. Two shapes:
  - state box (algebra-suite form): `{"domain": D, "ranges": {x: [lo, hi], …}, "expect": {"states": N, "satisfying": M}}`. Enumerates the box; every state that satisfies the predicate must step to one that does. `states` counts the box, `satisfying` the states that satisfy the predicate.
  - growth process (causal sets): `{"states_k_max": K0, "expect": {"states": N, "pairs": M, "widen": W}}`. Enumerates every reachable state with k ≤ K0 (every naturally labelled causet) and every admissible input. The invariants are checked on each state and on each successor. `pairs` counts the checked steps, and `widen` the steps that emit Widen at the cap.
- `process.live{within, zero | predicate, starts, inputs, states_k_max?}`: bounded liveness (§5.3).
  - `within`: the step bound B, an integer ≥ 1. Missing or null → **UnboundedLiveness**.
  - `zero` or `predicate` (exactly one): the target. `zero` is a list of expressions that must all be 0; `predicate` is an inline predicate in the form of `process.invariant` above (`zero`, `nonzero`, `member`, `holds`). The target must hold at some step n, 1 ≤ n ≤ B. The start values are available as `x0`, ….
  - `starts`: the start states. Either `{ranges, where_zero}`, a finite start box filtered by expressions that must be 0, or `"reachable"`, every reachable state with k ≤ `states_k_max` (growth processes).
  - `inputs`: `"all"` (every input sequence reaches the target within B), `"exists"` (some input sequence does), or `{"policy": name}`, a named deterministic input policy. A closed process (no `input`) has one input sequence and omits `inputs`.
  - For `"all"` and `"exists"` the process must declare a finite input set for each state: a fixed finite alphabet `input_set = {ranges, where_zero}` over the `input` variables, or a total enumeration indexed by state, `input: "stem"` (the down-closed subsets of the current order) or `input: "selection"` (all subsets of the current elements). An unbounded or undeclared input set is a format error. Each set is finite and a path has at most B steps, so the check is a finite tree search.
  - `{"policy": name}`: a function from the current state to one admissible input, from a closed registry (unknown name → format error). The only policy is `gregarious_mod3`: with k elements, the full stem {0, …, k−1} if k ≡ 2 (mod 3), else the empty stem. Under a policy the input sequence is determined, so the check is one path of at most B steps per start.
  - `states_k_max`: optional exploration bound for growth processes; with `starts: "reachable"` it is required.
  - Optional `domain` (evaluation domain) and `expect_starts` (expected number of start states).
  - Failure is **LivenessFails**. Legacy v0.1 causal-set fields map as `psi` → `zero` or `predicate` ("newborn is a post" is `{"holds": ["newborn_is_post(R)"]}`), `B` → `within`, `policy` → `inputs: {"policy": …}`, `expect_checked` → `expect_starts`, and `states_k_max` stays (with `starts: "reachable"`).
- `reject.expect_counterexample = {var: value, …}`: the point the inner check must report. For a failing `grid` (`CertificateInvalid[grid]`) it is the first failing point, e.g. `{"a": -1, "b": 1}` (RJ-43). For a failing `exhaustive` predicate invariant (`InvariantFails`) it is the first state whose successor fails.
- `domain = {grain: "Zmod", n, width}`: the library type Z/n (§2.1); division needs a unit divisor (§3.3).

**`certificate.uses_hypotheses`.** A field of the certificate, not of the claim; a claim-level `uses_hypotheses` is a suite-format error. It is proof data: the list of the claim's declared `nonzero` hypotheses that this certificate relies on. It is required when the multiplier has no positive constant term, because then `m ≠ 0` (and so the conclusion) rests on those hypotheses. Each entry must be one of the claim's `nonzero` hypotheses.

**`certificate.factorization`** (optional, any certificate of a claim with `nonzero` hypotheses): a supplied factorization for §3.3 rule 6, `[{"of": h, "c": c, "factors": [f1, f2, …]}, …]`, where `h` must be one of the claim's `nonzero` hypotheses and a repeated factor is listed again. The checker verifies `c·f1·f2·… − h ≡ 0` by multiplying out and trusts nothing else; a mismatch is `CertificateInvalid[witness]`. Without it, the checker computes the factorization itself (untrusted) and verifies it the same way.

**Meaning of `sos`.** Accepting the certificate proves `f(x) ≥ 0` at every point of the declared domain where `m(x) ≠ 0`. If `multiplier_sos` contains a positive constant term, then `m ≥ c > 0` everywhere and the claim is unconditional. This is how Artin-style certificates with a denominator are admitted. The Motzkin polynomial needs such a denominator (Example 8).

**Bounded quantifiers only.** `∀x∈Fin[n]`, `∀x∈grid` and `∃x∈Fin[n]` (with a witness) are allowed. In an `identity` claim the symbolic `vars` are indeterminates of a formal polynomial ring, so the claim is about one finite object (a normal form) and does not quantify over a completed set. An identity over Q specialises to any bounded domain where no overflow and no excluded denominator occurs. Over `F[p]` it must be checked with `field_p`.

**"For all grains" theorems are constructions:** `thm : (d : N[w]) → Σ(M : Model[d]). Cert[φ(M)]`, a total function. It is accepted if (a) the certificate is uniform, meaning an `identity` or `sos` with `d` as a symbolic variable that is checked once, or (b) it is checked for every `d` in a declared finite range. No other form is admitted.

### 4.2 The trusted checker (algorithm sketch)

```
check(file):
  1  lex/parse; reject: float or decimal literals ('.') → FloatLiteral[suite+]; unbounded ∀/∃;
     recursion or while/loop → NonTotal[suite+]
  2  elaborate: infer types; evaluate width/grain expressions to literals;
     check kind equality first (KindMismatch), then grain equality (GrainMismatch[suite+]);
       grains are compared only within one kind,
     declared width ≥ inferred width (WidthMismatch[suite+]);
     derive every NZ obligation (§3.3) or fail (DivisionByZero / NullLine / NullPoint)
  3  for each claim, dispatch on METHOD:
     compute:  eval with exact bigint/rational/F_p; canonical compare
     identity: for each (L,R): put each side over its NZ-justified denominator: L = a/b, R = c/d
               r := a·d − c·b in Q[vars] (sparse map monomial → rational, graded-lex)
               if field_p: reduce coefficients mod p;  if truncate: drop monomials of weight ≥ below
               accept iff r = 0, else IdentityFails
               (no polynomial gcd needed: cross-multiplication only)
     sos:      check positive weights and multiplier SOS (else CertificateInvalid[sos]),
               then identity(m·f, Σ…) (else CertificateInvalid[ident])
     grid:     enumerate the box in declared order; the first x with f(x) < 0 → CertificateInvalid[grid] reporting x;
               (checked, skipped) ≠ declared counts → CertificateInvalid[grid]
     order:    POCert or SPOCert in n³ bit tests, else CertificateInvalid[refl | irrefl | antisym | trans]
     conv_pair: S[i][j] = P[i][j] for i ≠ j, P[i][i] = 1, S[i][i] = 0, else CertificateInvalid[roundtrip]
     process:  §5.3
     reject:   run the inner check; pass iff the raised code equals expect_error (and its step and detail, if given)
     any use of an unsealed Rel where Order/StrictOrder is required → UncertifiedOrder
  4  seal: values whose type carries a certificate (Order, Perm, model symmetries) are built only here
```

Trusted base: bigint arithmetic (+ − × divmod gcd), sparse polynomials over Q and F_p (+ − × and comparison with 0), bit matrices, the interpreter for §2.5, and the elaborator for §3. Everything else (search, SOS solvers, prime finders, simplifiers) is untrusted and only produces certificates. Size target: under 3 kLoC in Rust and under 1.5 kLoC in the new language, small enough for one person to read in a day.

**Error codes (23).** The suite's codes are DivisionByZero, Overflow, NotInGrain, NullLine, NullPoint, NotGrounded, NoCompositionalInverse, IdentityFails, CertificateInvalid and NotCanonical. This spec adds GrainMismatch, KindMismatch, WidthMismatch, NonTotal, FloatLiteral, UnboundedQuantifier, EstimateAsExact, InvariantFails, LivenessFails, UncertifiedOrder, PreconditionFails, UnboundedLiveness and UndeclaredBound [suite+].

- `CertificateInvalid` carries a required `detail` tag naming the failing part. A `reject` entry may check it with `expect_detail`. There are 16 tags, all tested by the suites with `expect_detail`. Catch-all tags are not allowed: every failure gets the tag of the part that failed.

  | tag | fails | status |
  |---|---|---|
  | `refl` | POCert reflexivity: some `¬R[i][i]` | tested |
  | `irrefl` | SPOCert irreflexivity: some `R[i][i]` | tested |
  | `antisym` | POCert antisymmetry (for strict orders, asymmetry) | tested |
  | `trans` | POCert or SPOCert transitivity | tested |
  | `roundtrip` | a `conv_pair(P, S)` claim fails: S ≠ P − Δ or P ≠ S ∪ Δ | tested |
  | `perm` | PermCert: not a permutation of `Fin[n]` | tested |
  | `aut` | a declared symmetry is not an automorphism | tested |
  | `aut-complete` | a declared automorphism list is incomplete | tested |
  | `natural` | a claimed natural labelling is not a linear extension | tested |
  | `chain-cover` | a claimed chain cover is not a partition into chains | tested |
  | `antichain-partition` | a claimed antichain partition is not a partition into antichains | tested |
  | `est-bound` | a declared `Est` interval is empty or does not contain the value | tested |
  | `witness` | an existential claim's supplied witness fails its predicate (a claimed linear extension, element, factor, …). Not a catch-all | tested |
  | `sos` | an SOS weight `c_i ≤ 0`, or the multiplier is zero or not the stated SOS | tested |
  | `ident` | the certificate identity `m·f − Σc_i s_i² − Σ g_j σ_j ≡ 0` fails (a plain `identity` claim still raises IdentityFails) | tested |
  | `grid` | a grid point fails (the error reports the first one), or the declared counts don't match | tested |
- `UncertifiedOrder`: a relation with no order certificate is used where an order is required.
- `UndeclaredBound`: an `Est` has no producer-declared bound (§6.2).
- `PreconditionFails`: a process input violates the declared input precondition (e.g. a growth stem that is not down-closed). `InvariantFails` is about the state, not the input.
- `InvariantFails`: a declared state invariant fails. `LivenessFails`: a bounded liveness claim fails within its bound. `UnboundedLiveness`: a liveness claim has no declared step bound.

---

## 5. The process layer

### 5.1 Declaration

```
process P[K] {
  state   S[k]          finite type indexed by a size parameter k (k ≤ K)
  input   I[k]  with pre   finite (Unit if closed). External choices or random bits come in here; the step stays deterministic.
                        pre : expressions = 0 (suite `pre_zero`) or Fn[S[k] × I[k] → Bool]; false → PreconditionFails
  output  O             finite
  init    : S[k0]
  step    : Fn[S[k] × I[k] → S[k+δ] × (O + Widen + Halt)]     δ a declared literal ≥ 0
  growth  δ per step, cap K                                    at k = K the step must emit Widen or Halt
  invariant  name : e = 0 | Fn[S[k] → Bool] | Fn[S[k] × S[k] → Bool] (over step)  by inductive | exhaustive(K)
  live       name : "ψ within B(s) steps"  by bounded_live { B, certificate }
  symmetry   (§6.1, optional)
}
```

`step` is an ordinary total function (§2.5), so every step terminates. Every step emits exactly one output, so the process is productive. The process value itself is never "run to completion". Only the finite prefix `run(P, n, inputs) : Vec[n, O]` is a function, and every claim about a prefix is a function claim.

### 5.2 State growth

There are two disciplines and a process declares one:
- **(G1) Indexed.** The state after t steps has type `S[k0 + δ·t]`. The driver allocates the wider state.
- **(G2) Capped.** The state type is a fixed `S[K]`. A step that would exceed it outputs `Widen(v)` (carrying the offending value) or `Halt(Overflow)`. An external driver may restart the process with `lift : S[K] → S[K']`, which must be declared and total.

A silent overflow cannot be expressed, because `step`'s result type must type-check under §3.

### 5.3 Claims about processes

- **Invariant form.** An invariant is either an expression that must equal 0, which is canonical for polynomial invariants and is checked like an `identity` (suite `invariant: "e"`, `conserved`), or a decidable predicate on a finite state, checked by `exhaustive(K)` (e.g. Example 4's `W`).
- **Safety (invariant).** `I(init)` and `∀s,i. I(s) → I(π₁ step(s,i))`. There are two certificate forms. `inductive` is symbolic: in conserved form, `c(step(s)) − c(s) ≡ 0` is checked by `identity`, which is the suite's `certificate.inductive`. `exhaustive(K)` enumerates every state with k ≤ K that satisfies I, together with every input. Either way it is one finite check and needs no run.
- **Bounded run.** `run{steps, expect_states}` is a finite evaluation. Each input is checked against `pre` before the step (**PreconditionFails**). Errors report the step at which they occur (`expect_at_step`).
- **Liveness (only bounded).** "ψ holds within `B(s)` steps", where `B` is a declared total function. It is checked by (a) exhaustive enumeration over the declared start states and, for `inputs: "all"` / `"exists"`, a finite tree search over the declared finite input sets (depth ≤ B), or (b) a witness table plus a coverage check by `compute` or `grid`. Suite form: `live{within, zero | predicate, starts, inputs, states_k_max?}` (§4.1). A liveness claim with no bound is rejected with **UnboundedLiveness**. A bounded claim that fails is **LivenessFails**. A run-time monitor that counts steps is a *test*, not a certificate.

---

## 6. Model-level declarations

### 6.1 Symmetry (never in the kernel)

```
symmetry exact   G = ⟨g1,…,gm⟩ acting by act : Fn[G × X → X];  invariant f
                 cert: ∀ generator g: f(act(g,x)) − f(x) ≡ mult_g · constraint_g     (identity; CH-07 form)
                       or exhaustive over finite X
symmetry bounded k grains at resolution r:  ∀g, x ∈ grid_r: |f(act(g,x)) − f(x)| ≤ k·grain
                 cert: grid, or sos for (k·grain)² − Δ² ≥ 0
symmetry none
process_symmetry relabel over Sym(k), k ≤ K:
                 ∀π, s, i: step(π·s, π·i) = π·step(s,i) (outputs are mapped by the declared action),
                 cert: exhaustive(K) or identity
```

Checking only generators is sound because invariance under generators extends to the generated group; that extension is a kernel lemma. A model with no declaration has no symmetry, and nothing may assume one.

### 6.2 Estimates

```
Est[τ] = { value : τ, n : Count[w], spread : Bound, rule : tag }
Bound  ::= [lo, hi]                          rational interval (library Rat), lo ≤ hi
         | estimator(name, params)           a declared estimator with its parameters
```

- The kernel defines no implicit spread. Every `Est` carries an explicit bound declared by its producer; an `Est` without one is rejected with **UndeclaredBound** [suite+]. `r(1−r)` is only a library function for a declared Bernoulli estimator, not a default.
- No coercion `Est[τ] → τ` exists, and `=` is not defined on `Est`. Using an `Est` where an exact type is required raises **EstimateAsExact** [suite+].
- `exact(x) : Est[τ]` with `n = 1, spread = [x, x]` is allowed (exact to estimate is fine; the reverse is never allowed).
- Arithmetic on `Est` exists only through operations declared by a model's propagation `rule`. The kernel only checks that the types match.
- Comparisons return `Est[Bool]`. An Estimate may appear in reports, but never in `identity`, `sos`, `order`, or as an `NZ` justification.

Causal-set example: `height(P) : Count` is exact, while "estimates proper time" `τ̂ = c·height : Est[Rat]`.

---

## 7. Forbidden

| forbidden | how the kernel excludes it | code |
|---|---|---|
| floating point (`f32`, `f64`, decimal literals) | no float type; the lexer rejects `.` in numerals | FloatLiteral |
| `Real` and limits | no such type; series exist only as `Ser[τ,N]` truncations | (unrepresentable) |
| unbounded quantifiers | quantifiers must range over a finite type | UnboundedQuantifier |
| sqrt and root extraction | no operation; quadrance stays quadrance | (unrepresentable) |
| silent overflow or wrapping | widths grow by §3; narrowing is `narrow` / `within` → explicit `Overflow` | Overflow |
| implicit grain conversion | type equality includes the grain; only `regrain` / `divmod` change it | GrainMismatch |
| unbounded recursion and `while` in functions | only `fold` over finite bounds | NonTotal |
| division without an NZ proof | `/ : T × NZ(T) → T` | DivisionByZero / NullLine / NullPoint |
| estimates where exact values are required | distinct type, no coercion | EstimateAsExact |
| estimates with an implicit or missing spread | `spread : Bound` must be declared by the producer | UndeclaredBound |
| implicit ≤/< conversion, or an uncertified relation used as an order | distinct sealed kinds; explicit `to_strict` / `to_reflexive` | UncertifiedOrder |
| unbounded liveness claims | every `live` must declare `B` | UnboundedLiveness |
| completed infinite sets | every type is finite; infinity exists only as a `Proc` | (unrepresentable) |

---

## 8. Rust enforceability (the agreed criterion for a new language)

CT = compile time (type system or const generics). RT = runtime check in the library. CV = convention, lint or review only.

| # | rule | Rust | mechanism / gap |
|---|---|---|---|
| 1 | No floats in kernel types | CT | the kernel API has no float in any signature |
| 2 | No floats in **user** code | CV | `#![deny(clippy::float_arithmetic)]` plus a CI grep; `f64` can't be banned outright. **Gap** |
| 3 | Fixed width per value | CT | `Z<const W: u32>` or `typenum`. Values over 128 bits need a bigint backing |
| 4 | Width arithmetic (`w1+w2`, `max+1`) | CT* | stable Rust can't write `Z<{W1+W2}>` (`generic_const_exprs` is unstable). Use `typenum` type-level arithmetic, or macros. *Errors are ergonomically poor |
| 5 | Width bound depends on a **value** (`Fin[n]` with runtime n, loop counts, `clog2(s)` from data) | RT | Rust has no dependent types. **Gap** |
| 6 | Grain as part of the type, no implicit conversion | CT | phantom unit parameters (as in `uom`); Rust has no implicit numeric casts, and we provide no `From` impls |
| 7 | Kinds of length distinct | CT | newtypes `Len<Axis>`, `Len<QuadB>`, … |
| 8 | Overflow explicit | CT + RT | static widths make arithmetic exact by construction; `narrow` returns `Result`. The library never uses wrapping primitives |
| 9 | Division by zero is a type error | CT (shape) + RT (witness) | `NonZero<T>` (like `std::num::NonZeroU32`) is required by `div`. Constructing it is `Option`, or a const for literals. Symbolic hypotheses are RT |
| 10 | No sqrt | CT for kernel types | no such method. Users can still call `f64::sqrt` (see #2) |
| 11 | Certificates carried in types (`Order[n]`, `Perm[n]`) | CT (sealing) + RT (check) | private fields plus a checked constructor. The *proposition* is not a type, and `unsafe`/`transmute` can forge one. **Gap** |
| 12 | Functions total and terminating | CV | Rust allows `loop`, recursion and panics. A proc-macro lint can reject some patterns; otherwise use an interpreted DSL. **Gap** |
| 13 | Step productive (`S → (S,O)`) | CT (shape), CV (termination) | the signature `fn step(S,I)->(S,Out)` is enforced; termination is not. **Gap** |
| 14 | State growth rule δ per step | RT | the state type would depend on the step count. **Gap** |
| 15 | Bounded liveness | RT | a fuel counter and certificate checking at runtime. **Gap** |
| 16 | Bounded quantifiers only | CT within the API | quantifiers exist only as iterators over finite types. In arbitrary Rust: CV |
| 17 | Identity and SOS claims checked | RT | the checker is a library function |
| 18 | Exact vs Estimate | CT | distinct types, no `PartialEq` between them, no `Into` |
| 19 | Symmetry declarations | CT (trait shape) + RT (certificate) | |
| 20 | Independent second checker | CV | process rule: separate code base, shared suite |

**Reading the table.** Rows 2, 5, 11, 12, 13, 14 and 15 are runtime-only or convention-only. They match the known gaps. If these rules must be enforced statically, a new language is justified. That language needs dependent widths, certificates as types, a totality checker and process types with step bounds. The Rust library remains the reference implementation of the runtime checks.

---

## 9. Worked examples

All numbers below were computed by hand or by script and match the suite where cited.

### Example 1: Spread between two lines (suite CH-05)

```
let l1 : Line[Z[8]] = <1:2:0>       let l2 : Line[Z[8]] = <3:-1:0>
-- sline_b = (a1 b2 − a2 b1)² / ((a1²+b1²)(a2²+b2²))
--   a1 b2 : Z[16];  a1b2 − a2b1 : Z[17];  ²: Z[34]          numerator   (−1−6)² = 49
--   a1² + b1² : Z[17];  product : Z[34]                     denominator 5·10 = 50   (NZ: closed, nonzero ✓)
let sb : Len<spread_b>[34]@1 = sline_b(l1, l2)               -- 49/50
claim CH05 : sb = 49/50 ∧ sline_r(l1,l2) = 49/24 ∧ sline_g(l1,l2) = 49/24
             ∧ 1/sb + 1/sr + 1/sg = 2            by compute
```

The same value comes from direction vectors: `s_b([2,-1],[-1,-3]) = 1 − 1²/(5·10) = 49/50`. The quadrance `Q_b` has grain `u²` and the spread has grain `1`, so they cannot be added.

### Example 2: Pythagoras with quadrance (suite RT-02, RT-04)

```
let R1, R2, R3 : Pt[2, Z[8]@px] = [3,0], [0,4], [0,0]
let K1 = Q_b(R2,R3)   -- Len<quad_b>[19]@px² = 16
let K2 = Q_b(R1,R3)   -- 9
let K3 = Q_b(R1,R2)   -- 25
claim pyth_inst : K1 + K2 = K3                      by compute
claim pyth_sym  : vars x1,y1,x2,y2,x3,y3;  u = A1−A3, v = A2−A3
                  Q_b(A1,A2) − Q_b(A1,A3) − Q_b(A2,A3) ≡ (−2) · dot_b(u,v)     by identity
-- the hypothesis dot_b(u,v) = 0 enters as constraint × multiplier: the residual is a multiple of the constraint
let P = path(R1,R2)   -- Len<path>[10]@px = 7
K3 + P                -- rejected: KindMismatch (quad_b vs path). Kind is checked first, so the grain clash (px² vs px) is not reported
```

### Example 3: A 2D order with its partial-order certificate

```
let σ : Perm[4] = [0,1,2,3]      let τ : Perm[4] = [1,0,3,2]      -- PermCert ✓
let P : Order[4] = to_order(Order2D(σ,τ))
-- R = [[1,0,1,1],[0,1,1,1],[0,0,1,0],[0,0,0,1]]   (each of 0,1 below each of 2,3; 0‖1, 2‖3)
-- POCert: 4 reflexive + 12 antisymmetry + 64 transitivity bit tests → accepted, sealed
let h : Count[3] = height(P)            -- 2 (exact)
let t : Est[Rat[16]] = estimate_proper_time(P, n=1, spread=[lo,hi])   -- explicit declared bound; never compared with = to h
```

### Example 4: Sequential growth (transitive percolation) with a labelling-invariance invariant

```
process Grow[K=6] {           -- naturally labelled causet on k elements; weights p = a/b, q = 1 − p
  state  (C : Vec[k, Set[k]],  ea : N[8], eb : N[8])     C[j] = past of element j
  input  P : Set[k]  with pre downclosed(C,P)           -- stem chosen externally; not down-closed → PreconditionFails
  output (P, |max P|, k − |P|)                           -- transition weight p^|max P| · q^(k−|P|)
  init   ((), 0, 0)
  step   (C,ea,eb), P ↦ ((C ++ [P], ea + |max P|, eb + (k − |P|)), out)          δ = 1 element
  growth δ = 1, cap K: at k = K emit Widen
  invariant W : ea = links(C) ∧ eb = binom(k,2) − rels(C)      by exhaustive(5)
}
```

The invariant is checked over every (causet, stem) pair with k ≤ 5: 408 states, 5,231 pairs, 0 Widen, all passing (`tests/causal_sets/verify.py`, PR-02). The cap must be K = 6, since steps from k = 5 must not emit Widen. With K = 5 the same check gives 407 growth steps plus 4,824 Widen events (PR-03). It works because a new element adds exactly `|max P|` links and no existing link is broken, adds `|P|` relations, and adds `k` new pairs. Consequence: the weight of any labelled path is `p^links(C) · q^(binom(n,2)−rels(C))`. Both exponents are invariant under relabelling, so the probability of the final unlabelled causet does not depend on birth order (Rideout–Sorkin discrete general covariance). In RS99's `P(C) = W·p^L·q^(binom(n,2)−R)`, `W` counts distinct natural labellings, i.e. linear extensions / |Aut C|. Raw linear extensions fail: for the five 3-element orders at p = 1/2 the probabilities would sum to 15/8, not 1 (PR-05). The relabelling invariance of `links` and `rels` is declared as `process_symmetry relabel over Sym(k), k ≤ 5` and certified by `exhaustive(5)`.

### Example 5: Prime generator with liveness bound 2p (Bertrand)

```
process Primes {                                 -- capped discipline (G2), state N[16]
  state  p : N[16]        init 2
  input  Unit             output N[17] + Widen + Fail
  step   p ↦ let n = first q in p+1 .. 2p−1 with isprime(q)        -- fold, ≤ p−1 candidates
              (isprime(q): fold d in 2..q, stop at the first d with d·d > q; no sqrt)
             in  none    → (p, Fail)
                 n ≥ 2^16 → (p, Widen(n))
                 n        → (n, n)
  invariant isprime(p)                                              by inductive (a new state is always a value that passed isprime)
  live  "the output is not Fail, within 1 step and < p search iterations"  by bounded_live {
          chain = [2,3,5,7,13,23,43,83,163,317,631,1259,2503,4999,9973,19937,39869,79699]
          check: each q_i prime (trial division, by compute); q_{i+1} < 2·q_i; last ≥ 2^16
          coverage: ∀p ∈ [q_i, q_{i+1}): p < q_{i+1} < 2q_i ≤ 2p     (17 interval checks) }
}
```

At p = 65521 the step finds 65537 ≥ 2^16 and outputs `Widen(65537)`; it never wraps. The width grows by at most 1 bit per prime, because p' < 2p. Extending the process past 2^16 needs a longer chain, which is a certificate with about one prime per bit.

### Example 6: Ternary matrix–vector product with a declared accumulator

```
let W : Maxel[Tern, 4096, 4096]       let x : Vec[4096, Z[8]]
let y : Vec[4096, Z[20]] = W · x       -- Tern×Z[8] → Z[8]; Σ of 4096 terms → +clog2(4096) = +12 → Z[20]  ✓
let y16 : Vec[4096, Z[16]] = W · x     -- rejected at elaboration: WidthMismatch (inferred 20 > declared 16)
let y16 = map narrow[16] (W · x)       -- accepted: Vec[4096, Z[16] + Overflow], an explicit event per entry
-- small instance: W = [[1,0,−1],[1,1,1],[−1,1,0]], x = [127,127,−127] : Vec[3,Z[8]]
--   y = [254, 127, 0] : Vec[3, Z[10]];   narrow[8](y[0]) = Overflow(254)   (Z[8] max is 127)
```

### Example 7: Rejected programs

| program | rejected at | code |
|---|---|---|
| `let z = x − x in 1/z` (x symbolic) | elaboration: `z` normalises to 0, so there is no NZ derivation | DivisionByZero |
| `s_r([1,1], [2,1])` | elaboration: `dot_r([1,1],[1,1]) = 0`, a null line in red geometry | NullLine |
| `q_h([1,0,1],[0,1,2])` | `dot_h([1,0,1],[1,0,1]) = 0`, a null point | NullPoint |
| `within 8 { 100 + 100 }` on Z | evaluation: 200 > 127 | Overflow |
| `a : Z[8]@px; b : Z[8]@(px/2); a + b` | elaboration | GrainMismatch (use `regrain[2](a) + b`) |
| `let h = 0.5` | lexer | FloatLiteral |
| `scomp(E, [1,1], 7)` | the inner series has a constant term | NotGrounded |
| `claim : (x+y)² ≡ x²+y²` | the residual `2xy` ≠ 0 | IdentityFails |

### Example 8: Motzkin inequality (Artin certificate with a denominator)

```
let M = x⁴y² + x²y⁴ − 3x²y² + 1              -- ≥ 0 but not a sum of squares of polynomials
claim motzkin : M ≥ 0  by sos {
  multiplier x²+y²+1   multiplier_sos [(1,x),(1,y),(1,1)]          -- includes the constant 1, so m ≥ 1 and the claim is unconditional
  squares [(1, x²y − y), (1, xy² − x), (1, x²y² − 1), (1/4, xy³ − x³y), (3/4, xy³ + x³y − 2xy)] }
-- check: (x²+y²+1)·M − Σ ≡ 0  (verified by script)
```

---

## 10. Open questions

1. **Closed-width mode vs growing widths.** The suite narrows every intermediate to one domain width. The spec types growth statically and treats `within w` as sugar. We need to confirm that the two produce identical error codes and error locations.
2. **Specialising identities.** An identity proved over Q[vars] holds over F[p] only when denominators stay nonzero mod p. Should the checker derive this automatically, or require a separate `field_p` check?
3. **Quantifier-free induction.** PRA has a QF-induction rule, and the process `inductive` check is exactly an instance of it. Should a general `induction` method (base case plus step identity) be exposed for functions, and would that enlarge the trusted base?
4. **"For all grains" beyond a range.** The current options are a uniform symbolic certificate or a finite range of grains. Is there a third, finitist-acceptable form, such as a certificate-producing function whose output size grows with the grain, like the Bertrand chain?
5. **Randomness in processes.** Should probabilistic weights, such as `p^a q^b` in sequential growth, be typed as exact `Rat` objects (claims about the measure) while sampled frequencies are `Est`? And how are random input streams declared?
6. **Kernel or library.** Projective proportion equality (UH-01 note), maxel product conventions, box `caret` on anti-boxes (unspecified in MF229/231), and polynumber composition width bounds: which of these belong in the trusted kernel and which in a library?
7. **Bigint threshold.** Should widths above 128 bits always use bigint backing (simplest), or should the representation depend on the width (faster, more trusted code)?

## Resolved after review (v0.1 notes)
- **Width rules (closed):** conservative rules are frozen (`add: max(w1,w2)+1`, `mul: w1+w2`). They depend on types only, so independent implementations agree exactly.
- **Exact symmetry (closed):** the checker trusts generators. Invariance under each generator implies invariance under the generated group (finite induction on word length; inverses are powers in a finite group). If a model names its group independently of the generators, the checker must also confirm generation, e.g. by matching order via Schreier–Sims (polynomial time for permutation groups).
- **Bounded symmetry caveat:** the generator rule does NOT transfer. Per-generator error k compounds to up to kL over words of length L, so a bounded-symmetry certificate states its bound as a function of word length, or is checked over the whole group.
- **Example 4 cap:** `Grow` has K = 6, not 5. 5,231 (state, stem) pairs need K = 6. Taken literally, K = 5 gives 407 growth steps plus 4,824 Widen events. Rerun: PR-02 = 408 states, 5,231 steps, 0 Widen; PR-03 = 407 steps, 4,824 Widen.
- **CertificateInvalid detail:** required. The tags are the suites' short tags, `{refl, irrefl, antisym, trans, roundtrip, perm, aut, aut-complete, natural, chain-cover, antichain-partition, est-bound, witness, sos, ident, grid}` (§4.2). Test entries may check it with optional `expect_detail`.
- **UncertifiedOrder (new):** a relation with no order certificate is used where an order is required.
- **PreconditionFails (new):** a process input violates the declared precondition `pre` (e.g. a growth stem that is not down-closed). Distinct from `InvariantFails`, which is about the state.
- **UnboundedLiveness (new):** a liveness claim has no declared step bound. Distinct from `LivenessFails`, which is a bounded claim that fails.
- **Est spread (closed):** the kernel defines no implicit spread. Every `Est` carries an explicit producer-declared bound, a rational interval or a declared estimator with parameters. `r(1−r)` is only a library function for a declared Bernoulli estimator.
- **Orders:** reflexive (`Order`, ≤) and strict (`StrictOrder`, <) are distinct kernel kinds. `to_strict` / `to_reflexive` remove / add the diagonal, are total on a finite carrier, cannot fail, and are never implicit (§2.4).
- **Growth probabilities:** in Rideout–Sorkin `P(C) = W·p^L·q^(binom(n,2)−R)`, `W` = distinct natural labellings = linear extensions / |Aut C|. Raw linear extensions give a sum of 15/8 over the 3-element orders at p = 1/2 (Example 4).
- **Rationals (closed):** `Fr[w]` is not a kernel type. Rationals and spreads are the library type `Rat`, built from integer pairs with a nonzero denominator under the same divisor rule (§2.1, §3.3). A width tighter than the conservative rule is allowed only through a certified `order` claim that the value fits; then narrowing raises no `Overflow` (§3.1).
- **conv_pair:** the checked claim `conv_pair(P, S)` asserts that a separately supplied `Order` P and `StrictOrder` S are conversions of each other (S = P − Δ, P = S ∪ Δ). It fails with `CertificateInvalid[roundtrip]`. The built-in `to_strict` / `to_reflexive` are total and cannot fail, so `roundtrip` applies only to `conv_pair` (§2.4, §4.1).
- **witness is not a catch-all:** `witness` means an existential claim's supplied witness fails its predicate (a claimed linear extension, element, factor, …). Catch-all tags are not allowed (§4.2).
- **UndeclaredBound (new):** an `Est` with no producer-declared bound (§6.2). Error codes: 23.
- **sos, ident, grid tags:** added to the CertificateInvalid table (16 tags), now tested by the algebra suite with `expect_detail`.
- **ident spelling, tags tested:** the identity tag is `ident`. No "no tag yet" wording remains. `sos`, `ident` and `grid` are tested by the algebra suite with `expect_detail`, so all 16 tags are tested.
- **Kind before grain:** when both apply, `KindMismatch` is checked before `GrainMismatch`, because grains are compared only within one kind (§4.2, Example 2). Suite entry RJ-37 (Wildberger) expects GrainMismatch for `K3 + P` and must change to KindMismatch.
- **UndeclaredBound:** confirmed present (§4.2, §6.2, §7). 23 codes.
- **Grid failures:** a failing grid point raises `CertificateInvalid[grid]` and the error reports the first failing point, in declared range order. A grid certificate claims every listed point passes, so one counterexample invalidates it.
- **Suite fields:** `pre_zero`, `pre_multipliers`, `live{within, zero, starts}`, `run.inputs`, `perm2d` and `strict_form` are defined in §4.1 with the meanings used by `tests/verify.py`.
- **Invariant form:** an invariant is an expression that must equal 0 (canonical for polynomial invariants, identity style) or a decidable predicate on a finite state (§5.1, §5.3).
- **Factor rule:** §3.3 rule 6. A factor of a declared nonzero expression is nonzero, given a factorization certificate that the checker multiplies out exactly. Sound over Z, Q and F_p (no zero divisors).
- **Closed §10 items:** the NZ-derivation item (old 2; the algebra suite tests divisor derivations) and the new-error-codes/tags item (old 9; every code and tag has a `reject` entry across the two suites). 7 items remain open.
- **sos `uses_hypotheses`:** lists the declared `nonzero` hypotheses the certificate depends on. Required when the multiplier has no constant term. The algebra suite uses the same name.
- **Factor rule is untrusted search:** §3.3 rule 6. The checker may compute the factorization or take one supplied by the entry, but trusts only the exact multiply-out. It holds only in integral domains (Z, Q, F_p and polynomial rings over them). It fails in Z/n for composite n (`2·3 = 0` in Z/6).
- **JSON forms:** a predicate invariant is written inline as `{"predicate": {zero, nonzero, member}, "name"?}` (algebra-suite structure; `name` is an optional label). A failing grid entry uses `expect_counterexample`. Causal-set named invariants move to the inline form, keeping the name as the label (§4.1 "Suite field names").
- **uses_hypotheses placement:** `uses_hypotheses` belongs to the certificate, not the claim. It is proof data naming which of the claim's `nonzero` hypotheses the certificate relies on (§4.1).
- **Z/n:** a library type like `Rat`. Division needs a certified unit divisor: an inverse witness u with a·u ≡ 1 (mod n), checked by multiplying out. This is the general divisor rule of §3.3. A nonzero F_p element and a nonzero rational denominator are the special cases.
- **`holds` predicates:** `predicate` gets a fourth optional part, `holds`, a list of calls to built-in decidable predicates. The registry is closed (`rel_is_order`, `top_maximal`, `pasts_unchanged`, `natural_rel`, as used by the causal-sets suite). Each implementation implements them independently, and an unknown name is a suite-format error, not a pass (§4.1).
- **Two-state predicates:** `"over": "step"` marks a predicate checked on every transition. It may refer to the previous state as `R_prev`. Without it, a predicate is a one-state invariant checked on every reachable state (§4.1).
- **Invariant lists:** `process.invariant` is one invariant or a list, where a list means all must hold. The bare `{"zero": "e"}` object is not a spec form: use `"e"` or `predicate.zero`.
- **exhaustive is an object:** `certificate.exhaustive` is `{domain, ranges, expect{states, satisfying}}` for a state box, or `{states_k_max, expect{states, pairs, widen}}` for a growth process. A bare integer is not allowed.
- **Supplied factorizations:** optional `certificate.factorization = [{of, c, factors}]` (standard factorization shape), verified by multiplying out; a mismatch is `CertificateInvalid[witness]` (§3.3 rule 6, §4.1).
- **uses_hypotheses only in the certificate:** a claim-level `uses_hypotheses` is a suite-format error.
- **v0.1.1 liveness form:** `live{within, zero | predicate, starts, inputs, states_k_max?}`, with `inputs` = `"all"`, `"exists"` or `{policy}`. `"all"` / `"exists"` need a declared finite input set per state (a fixed alphabet or a state-indexed enumeration such as down-closed stems); otherwise it is a format error. The check is a finite tree search of depth ≤ `within`. Legacy v0.1 causal-set `psi`, `B`, `policy` map to `zero`/`predicate`, `within`, `inputs.policy`; `states_k_max` stays.
- **v0.1.1 closed schema (narrowed):** only the fully defined objects are closed (`live`; `live.starts`; `live.inputs` (the `{policy}` form); `input_set`; an inline invariant `{predicate, name, over}`; `predicate` `{zero, nonzero, member, holds}`; `certificate.exhaustive` (both shapes) and its `expect`; each `certificate.factorization` item `{of, c, factors}`; and `certificate.uses_hypotheses` (a list of strings)); an unknown field in one of them is a format error. Every other object is open in v0.1.1. v0.2 closes the whole entry schema via a machine-readable schema file co-written by both suite owners.
- **v0.1.1 entry metadata:** `id`, `area`, `title`, `source`, `verification`, `features` are non-semantic; checkers must not let them affect any result.
- **v0.1.1 registry:** `newborn_is_post(R)` stays in the `holds` registry (approved).

---

## Appendix A. Fields used by suites but not yet in the spec (v0.2 work)

Found by comparing every JSON key in the frozen v0.1.1 suites with the field names in the spec. Keys that are variable names (inside `inputs`, `expect`, `ranges`, `step`, `init`, …) are skipped. These objects are open in v0.1.1. v0.2 must define them or drop them.

**Wildberger suite (`tests/wildberger_suite.json`)**

| field | entries |
|---|---|
| `types{inputs{…carrier, width, grain, kind}, declare{…width, grain, kind}}` | KD-01, KD-02, KD-03, RJ-17, RJ-18, RJ-19, RJ-37 |
| `claims_nonneg` (sos, grid) | IN-01, IN-02, IN-03, IN-04, IN-05, RJ-12, RJ-22, RJ-32, RJ-33, RJ-40, RJ-41, RJ-43 |
| `blocks` (sos_multi) | IN-01, IN-02, IN-03, IN-05 |
| `checks` (all) | HC-09, KD-07, PR-03 |
| `base_value` (process) | KD-08, PR-01, PR-02, PR-03, RJ-28 |
| `run.claim_domain` | KD-08, PR-01, PR-03, RJ-28 |
| `run.symbolic`, `params` | PR-02 |
| `series{…monomial, indices, coeff, table}` | HC-03, HC-04, HC-05, HC-08, HC-09, HC-11 |
| `decimal[{name, digits, expected}]` | HC-06, HC-12, KD-05 |
| `defs[{name, params, body}]` | KD-04, RJ-20 |
| `inverse_witness` (Z/n unit witness, §3.3) | KD-10, RJ-45 |
| value encodings `{rel}`, `{bar}`, `{anti}` | `rel`: KD-07, RJ-27; `bar`: BX-06; `anti`: BX-07 |

**Causal-sets suite (`tests/causal_sets/causal_set_suite.json`)**

| field | entries |
|---|---|
| `model` (process) | PR-01, PR-02, PR-03, PR-04, PR-05, PR-06, PR-07, PR-09, PR-10, PR-11, RJ-12, RJ-13, RJ-14, RJ-15, RJ-18, RJ-28, RJ-30 |
| `growth{delta, cap}` | same 17 process entries |
| `dynamics{kind, …}` | PR-01, PR-05, PR-06, PR-07 |
| `measure{n, covariance, covariant_form, raw_linext_sum, expect_class{…causet, P, W}}` | PR-05, PR-06, PR-07 |
| `expect_est`, `expect_exact` (with `bound.interval`, `bound.estimator`) | ES-01, ES-02 |
| `tags` | ES-01, RJ-09, RJ-10, RJ-11, RJ-25, RJ-27 |
| `checks` (all) | PR-07 |
| `holds` name `newest_is_post(R)` (the registry name is `newborn_is_post(R)`, §4.1; an unknown name is a format error) | PR-09, PR-11, RJ-15, RJ-18, RJ-30 |
