# ConLean

A formal specification of Lean 4's core kernel type theory and its consistency statement `ConLean : Prop`, written directly in Lean 4—along with formal spec stress tests, a real Lean 4 → `ConLean` translator & independent type checker, and a direct semantic attempt at proving consistency.

## Gödel's Second Incompleteness Theorem (And Trying Nevertheless)

Proving `ConLean` outright inside Lean 4 (using only Lean's standard axioms) is **ruled out by Gödel's Second Incompleteness Theorem** (assuming Lean 4 is consistent and our specification faithfully captures Lean 4's kernel).

**We tried it nevertheless** in [`ConLean/GodelWall.lean`](ConLean/GodelWall.lean) and [`ConLean/FiniteUniv.lean`](ConLean/FiniteUniv.lean) using Aczel's universe-polymorphic iterative set-theoretic model (`ZFSet.{u} : Type (u + 1)`):

- **What succeeds unconditionally (zero extra axioms, zero `sorry`):**
  1. **Impredicative Calculus of Constructions (`ConLean/GodelWall.lean`):**
     By embedding `ZFSet.{0} : Type 1` inside `ZFSet.{1} : Type 2` as an actual Grothendieck universe `type0Set`, we prove `ConLean.GodelWall.conLean_bound1_pure_consistent`:
     ```lean
     ¬ ∃ (proof : VExpr),
       HasType (some 1) Prelude.pureBaseEnv [] [] proof (.const "False" [])
     ```
  2. **Fixed finite-universe Grothendieck towers (`ConLean/FiniteUniv.lean`):**
     We construct an inductive universe-tower step `FinUnivTower.succ : FinUnivTower.{u} k → FinUnivTower.{u + 1} (k + 1)` (bumping Lean's meta-universe by 1 at each level) and instantiate concrete towers `tower1 .. tower4` in `Type 2 .. Type 5` to prove:
     - `ConLean.FiniteUniv.conLeanBoundedDefs_1 : ConLeanBoundedDefs 1` (in `Type 2`)
     - `ConLean.FiniteUniv.conLeanBoundedDefs_2 : ConLeanBoundedDefs 2` (in `Type 3`)
     - `ConLean.FiniteUniv.conLeanBoundedDefs_3 : ConLeanBoundedDefs 3` (in `Type 4`)
     - `ConLean.FiniteUniv.conLeanBoundedDefs_4 : ConLeanBoundedDefs 4` (in `Type 5`)

     Each theorem unconditionally establishes consistency of Lean 4's **full prelude** (`False`, `Iff`, `Eq`, `Nonempty`, `Nat`, `Quot`, `propext`, `Quot.sound`, `Classical.choice`, with all recursors, `Iff`/`Nonempty` projections, `Nat` literals, ι-reduction, and `quot_red`) plus **universe polymorphism** and **arbitrary chains of `defnDecl`/`opaqueDecl` extensions** across `Sort 0 .. Sort (k - 1)`. *(Extending this further to arbitrary user-defined mutual indexed `inductDecl` blocks beyond the 5 prelude inductives is the remaining W-type/Knaster-Tarski step for full `ConLeanBounded k`.)*
- **Where the proof hits Gödel's wall:**
  Modeling any fixed concrete bound `some k` works via `FinUnivTower.{k} k` in `Type (k + 1)` (`k` nested Grothendieck universes). Quantifying over **all** `k : Nat` (`∀ k, ConLeanBoundedDefs k`) or proving full `ConLean` (`bound = none`) requires a single carrier `V` containing an infinite tower `U 0 ∈ U 1 ∈ U 2 ∈ ...` (`Type ω`), which Lean's universe checker forbids—unless you assume a stronger foundation (`UniverseTowerModel`, i.e., relative consistency as in `lean4lean`, `con-leche`, and `Rocq4All`).

## Overview

### Formal Specification (`ConLean`)
- [`ConLean/Level.lean`](ConLean/Level.lean) — Universe level algebra (`zero`, `succ`, `max`, `imax`, `param`), semantic equivalence/ordering, positivity (`IsPos`), and derivation-wide universe bounds (`Bounded`).
- [`ConLean/Expr.lean`](ConLean/Expr.lean) — De Bruijn kernel expressions (`bvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`, `proj`, `lit`) and simultaneous substitution.
- [`ConLean/Env.lean`](ConLean/Env.lean) — Declarations (`defnDecl`, `opaqueDecl`, `quotDecl`, `inductDecl`), strictly positive mutual inductive families with recursor generation, and Lean 4's standard prelude (`False`, `Iff`, `Eq`, `Nonempty`, `Nat`, `Quot`, `propext`, `Quot.sound`, `Classical.choice`).
- [`ConLean/Kernel.lean`](ConLean/Kernel.lean) — Typing (`HasType`) and **typed** definitional equality (`IsDefEq`, $\Gamma \vdash e_1 \equiv e_2 : A$) with $\beta, \zeta, \delta, \eta$, proof irrelevance, Quotient computation, mutual $\iota$-reduction, structure projections and $\eta$, `Nat` literal reductions, and semantic subsingleton elimination.
- [`ConLean/Consistency.lean`](ConLean/Consistency.lean) — Definitions of `ConLean`, `ConLeanPure`, and `ConLeanBounded k`, monotonicity (`conLean_implies_bounded`), full prelude well-formedness proofs, sample object-level derivations, and exploit-rejection proofs (`unsoundTwoPoly_rejected`).
- [`ConLean/Tests.lean`](ConLean/Tests.lean) — Formal stress tests directly against `HasType`/`IsDefEq`/`InductiveBlockWF` (mutual `Even`/`Odd` + mutual $\iota$-reduction, dependent `Sigma` projections & structure $\eta$, higher-order `Acc` subsingleton elimination, derived K-reduction on `Eq.rec`, and negative-inductive rejection).
- [`ConLean/GodelWall.lean`](ConLean/GodelWall.lean) — Direct attempt to prove consistency via Aczel's iterative sets (`ZFSet.{u}`): proves `conLean_bound1_pure_consistent` unconditionally in `Type 2` and pinpoints the exact `Type ω` universe wall separating fixed finite bounds from full `ConLean`.
- [`ConLean/FiniteUniv.lean`](ConLean/FiniteUniv.lean) — Inductive finite Grothendieck universe tower (`FinUnivTower.{u} k` with `base` and `succ`), semantic interpretation of Lean 4's full prelude + all 3 axioms + `Quot` + `Nat` + universe polymorphism + `defnDecl`/`opaqueDecl` extensions, and unconditional consistency theorems `conLeanBoundedDefs_1`..`conLeanBoundedDefs_4` (zero extra axioms, zero `sorry`).

### Real-Lean End-to-End Testing (`conlean-check`)
- [`ConLean/Checker.lean`](ConLean/Checker.lean) — Standalone executable type checker faithfully implementing `ConLean`'s kernel rules (without calling Lean's C++ kernel).
- [`ConLean/Bridge.lean`](ConLean/Bridge.lean) — Translates real elaborated Lean 4 declarations directly from `Lean.Environment` into `ConLean` and checks them transitively.
- [`ConLean/BigExamples.lean`](ConLean/BigExamples.lean) & [`Main.lean`](Main.lean) — Runs negative/exploit rejection tests, real Lean 4 examples (Diaconescu's theorem, `Nat` arithmetic, `List.reverse_reverse`, indexed `Vec`, mutual `Even`/`Odd`, `Sigma` structure $\eta$, `Quot` unordered pairs, `Acc`), and Lean 4's real `Init` standard library through `ConLean.Checker`.

## Building & Checking

With Nix:

```bash
nix flake check
nix build
nix develop
```

Or directly with Lake:

```bash
lake build
lake exe conlean-check
```
