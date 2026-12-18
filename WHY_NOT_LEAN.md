# Base-Unit Mathematics and Why Lean Is Not the Right Foundation

## 1. The Philosophy: Discrete, Base-Unit, Rational Mathematics

Most modern mathematics—and almost every mainstream proof assistant—is built on top of the continuum: completed infinite sets, infinitely divisible real numbers, and non-computational existence claims. We are building a formal mathematical language on a different foundation: **discrete, base-unit, rational mathematics**.

For readers unfamiliar with this perspective, the core principles are straightforward:

- **Every dimensional quantity starts from a declared base unit (*grain*).** You never work with bare, infinitely divisible magnitudes. A length, count, quadrance, time step, or weight is an exact integer multiple of an explicit indivisible unit. If a problem needs finer resolution, you explicitly regrain to a finer base unit rather than assuming a continuum underneath.
- **Exact arithmetic and exact rational ratios.** Rational numbers (`Rat[w]@g`) are concrete, reduced integer pairs `(n, d)` with a verified nonzero denominator—never equivalence classes of infinite Cauchy sequences or Dedekind cuts. Crucially, rationals do *not* imply a continuum: dimensional measurements start as exact integer multiples of their declared grain, while rational pairs represent **exact ratios of integer grain counts**—whether dimensionless proportions (slopes, spreads, probabilities) or compound rates (such as `px/tick`).
- **Every object is genuinely finite.** Numbers, sets, arrays, and structures are finite by construction, and in our formal kernel every concrete type carries an explicit bound (*width*). Completed infinities are rejected as **conceptually and ontologically incoherent**—a finished process with no finish cannot correspond to any coherent mathematical object, even when a formal rulebook manipulates symbols for it without deriving a syntactic contradiction ($P \land \neg P$)—not merely because computers have limited memory.
- **Finite truth and schematic generality are broader than brute-force computation.** Rejecting completed infinities does *not* mean equating truth with what a physical computer can expand in RAM. Two distinct finite mechanisms handle general claims without completed infinities: (1) **formal polynomial-tuple equality** in $\mathbb{Z}[n]$ (already implemented in the v0.2 checker), where an identity such as $(n+1)^2 = n^2 + 2n + 1$ compares two finite coefficient tuples and instantiates schematically for any concrete integer at any sufficient declared width (without overflow); and (2) **quantifier-free equational and inductive rules** (in the spirit of Skolem's Primitive Recursive Arithmetic, tracked as a planned extension in `KERNEL_SPEC_v0.md` §10 Q3), which establish facts about colossal finite integers such as the evenness of $2 \cdot 10^{10^{100}}$ without expanding them digit-by-digit in RAM.
- **Finiteness should be enforced by the foundation, not by convention.** It is not enough to promise to stay finite inside a language whose rules quietly license completed infinities. The trusted kernel itself should make them unexpressible.

---

## 2. What Lean's Kernel Actually Is

When people ask why we don't simply build on **Lean 4**, it helps to look directly at Lean's trusted C++ kernel (~8,400 lines across `kernel/`) rather than arguing against a caricature.

Lean's kernel is cleaner than many critics assume:
- **No classical axioms are hardcoded.** The Axiom of Choice, the Law of Excluded Middle, and the real numbers are *not* built into the C++ kernel; they are added later as external axioms through `add_axiom` (`environment.cpp`).
- **Dependent types are a good fit in spirit.** Expressing base-unit grains, explicit widths, nonzero divisors, and sealed finite structures is natural in a dependent type system.
- **It already does some finite checking.** `type_checker.cpp` supports proofs by reflection (`decide`) and fast exact natural-number reduction (`reduce_nat`), bounded by a 128 MB memory cap (`LEAN_NAT_MAX_SIZE`).

Despite those strengths, reading the kernel code makes clear why Lean cannot serve as our foundation—neither as shipped nor as a modified fork.

---

## 3. How a Finite Computer "Handles" Infinite Totalities

A natural question arises whenever we say Lean's kernel bakes in completed infinities: *if completed infinities are conceptually incoherent, and a CPU only has finite RAM, how can Lean's C++ code possibly be dealing with them?*

The answer is that **Lean's C++ never touches an actual infinity**. Every expression in memory (`expr.h`) is a finite syntax tree, and every check finishes in finitely many steps. What Lean actually runs is a **finite symbol-rewriting game whose rules *pretend* completed infinities exist**:

- When you define an infinitely branching ordinal node `lim(f)` where `f : Nat → Ord`, `f` is never an infinite list in RAM—it is a tiny finite formula (`λ n => ...`), and `lim(f)` just wraps a one-word tag around that formula.
- When you apply the recursor `Ord.rec` to `lim(f)` (`inductive_reduce_rec`), the kernel does *not* evaluate `f(0), f(1), f(2), ...` to the end. It performs **one finite symbolic substitution**, handing back an unevaluated recipe `λ n => Ord.rec(f n)` and moving on.

To be clear, symbolic manipulation itself is not the problem: proving that $2 \cdot 10^{10^{100}}$ is even, or verifying $(n+1)^2 = n^2 + 2n + 1$ as a polynomial identity, *also* operates on finite syntax trees rather than expanding values in RAM. The dividing line is **what the symbol refers to**. A symbolic tree for $2 \cdot 10^{10^{100}}$ names a definite, coherent finite integer; a symbolic tree for `lim(f)` manipulates grammar for a structurally infinite totality that cannot exist in any universe.

The system doesn't crash or prove `0 = 1` because **syntactic consistency is much weaker than ontological coherence**. A computer can faithfully police a contradiction-free finite rulebook whose symbols are labeled "completed infinity" or "transfinite ordinal," precisely because it only checks grammar and finite rewrite rules without ever constructing the infinite objects those symbols claim to name.

---

## 4. Four Reasons Lean Doesn't Get the Job Done

The mismatch isn't just in Mathlib or Lean's classical axioms. Four commitments baked directly into the C++ kernel clash with a discrete, base-unit foundation:

### 1. Infinitary Inductives and Completed Function Spaces
Even with zero classical axioms, `inductive.cpp` (`check_positivity`) permits constructors that take an entire infinite function as a single input—such as `lim : (Nat → T) → T`—and automatically generates transfinite induction rules over them. That is specifically how type theory builds Cantor's transfinite ordinals ($\omega, \omega+1, \dots$). Alongside primitive infinite function spaces (`Nat → Nat`) and an unbounded type-universe hierarchy (`level.cpp`), this gives the kernel proof-theoretic strength exceeding ZFC (matching ZFC plus infinitely many inaccessible cardinals). Lean's 128 MB `LEAN_NAT_MAX_SIZE` limit is an engineering denial-of-service guard, not a mathematical bound.

### 2. Impredicative `Prop` and Proof Irrelevance
Normally, Lean avoids Russell's paradox by stacking types in levels (`Type 0`, `Type 1`, `Type 2`, ...), where quantifying over a level pushes the result up a level. `Prop` (`Sort 0`) breaks that rule on purpose via `mk_imax(u, 0) = 0` (`type_checker.cpp`): a proposition quantifying over *all* propositions—or *all* types in an arbitrary universe—collapses right back into `Prop`, treating that unbounded collection as a finished totality that already contains the proposition being defined. On top of that, `is_def_eq_proof_irrel` treats any two proofs of the same `Prop` as definitionally identical. While Lean does preserve constructive witnesses inside `Type` and `Sigma` types, our objection is deeper: an impredicative, proof-irrelevant `Prop` universe should not exist in the trusted kernel at all. Baking it into the foundation licenses circular quantification over unbounded totalities and encourages libraries to erase concrete witness structure by default.

### 3. Abstract Quotients Without Canonical Forms
`quot.cpp` builds quotient types (`Quot α r`) into the kernel, collapsing any `Prop`-valued relation into equivalence classes with no canonical representative or normalization algorithm. From `Quot.sound` and `Quot.lift` alone, Lean derives function extensionality (`funext`) for free and gains the exact machinery used to construct non-computational objects like Cauchy reals. In a rational, base-unit framework, equivalence should mean an explicit canonical form (such as reducing a fraction with `gcd`) or an explicit finite procedure.

### 4. Computational and Representational Mismatch
Even on the engineering side, Lean's kernel is a symbolic proof checker, not a native discrete engine:
- **Fast arithmetic is a hardcoded binary-`Nat` escape hatch.** Logically, `Nat` is unary Peano (`zero` / `succ`). To stay practical, `reduce_nat` (`type_checker.cpp`) hardcodes 15 unsigned `Nat` operations (plus two `ByteArray` operations) in C++. Everything else—signed integers, exact rationals, base-unit arithmetic, balanced ternary, or matrix checks—falls back to slow symbolic term rewriting unless you keep patching new special cases into the trusted kernel.
- **Arrays aren't real arrays to the checker.** When a recursor inspects a `ByteArray` literal (`byte_array_lit_data` in `inductive.cpp`), the kernel unpacks it into a linked `List` of `UInt8` cons-cells—workable for small symbolic proofs, but a poor fit for verifying discrete numerical or array-level computations directly.

---

## 5. Why Forking Lean Doesn't Pay Off

In principle, you could fork Lean's C++ kernel and perform surgery: lock down `add_axiom`, delete `quot.cpp`, replace `mk_imax` with predicative `max`, remove `is_def_eq_proof_irrel`, restrict `inductive.cpp` to finitary constructors, drop the type-universe hierarchy, and add native grains, widths, signed integers, rationals, and arrays.

The problem is what happens the moment you make those cuts: **you break Lean's elaborator, tactics, standard library (`Init`), and `Mathlib`**, all of which depend on `Prop`, proof irrelevance, `Quot`, and unbounded `Nat`. You end up maintaining thousands of lines of C++ originally written to police infinite type-theoretic machinery you don't want, with none of the ecosystem benefits that make Lean attractive in the first place.

---

## 6. The Better Path

Reading Lean's kernel teaches a clear design lesson: most of its ~8,400 lines exist to manage the infinite apparatus we are deliberately leaving behind—the type-universe hierarchy, impredicative elimination, strict positivity for infinitary inductives, quotient reduction, and complex definitional-equality heuristics.

Drop that apparatus and build directly around our principles—finite types, declared base-unit grains and widths, quantifier-free finitary algebra, native exact integers/rationals/arrays, and explicit finite certificates—and the **target architecture** is a compact, auditable trusted kernel (under ~3,000 lines of core primitives) that is faithful to the mathematics by construction. In the current v0.2 prototype, the core primitives (`rust/src/kernel/`) sit at 3,770 lines (including the 1024-bit finite `BigInt` module), while the full end-to-end `granum_check` trusted computing base—including the arithmetic/certificate library (`rust/src/library/`, 3,480 lines) and the JSON claim checker (`rust/src/checker/` + CLI, 5,998 lines)—is 13,248 lines of dependency-free, `#![forbid(unsafe_code)]`, float-free Rust. Quantifier-free provers such as **ACL2** are closer in spirit to this philosophy than Lean, though they do not build native grains, explicit widths, or kinded measures into their core types.

We shouldn't overstate what a small kernel solves, though. In any real mathematical language, the trusted kernel is roughly 10% of the engineering problem; the other 90%—parsing, elaboration, symbolic width inference, proof automation, and reusable libraries—still has to be built carefully on top of it. Building a clean kernel from scratch does not eliminate that work, but it ensures the 90% is built on a foundation that actually matches our mathematics rather than fighting an infinitary kernel at every step.

Lean still has one sensible role: **outside** our foundation, as an external bridge if we ever want to formalize meta-theorems about our kernel for a mainstream mathematical audience. As the foundation itself, however, it solves the wrong problem on the wrong assumptions.
