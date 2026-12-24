# ConLean

A formal specification of Lean 4's core kernel type theory and its consistency statement `ConLean : Prop`, written directly in Lean 4—along with formal spec stress tests and a real Lean 4 → `ConLean` translator & independent type checker.

## Overview

### Formal Specification (`ConLean`)
- [`ConLean/Level.lean`](ConLean/Level.lean) — Universe level algebra (`zero`, `succ`, `max`, `imax`, `param`), semantic equivalence/ordering, positivity (`IsPos`), and derivation-wide universe bounds (`Bounded`).
- [`ConLean/Expr.lean`](ConLean/Expr.lean) — De Bruijn kernel expressions (`bvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`, `proj`, `lit`) and simultaneous substitution.
- [`ConLean/Env.lean`](ConLean/Env.lean) — Declarations (`defnDecl`, `opaqueDecl`, `quotDecl`, `inductDecl`), strictly positive mutual inductive families with recursor generation, and Lean 4's standard prelude (`False`, `Iff`, `Eq`, `Nonempty`, `Nat`, `Quot`, `propext`, `Quot.sound`, `Classical.choice`).
- [`ConLean/Kernel.lean`](ConLean/Kernel.lean) — Typing (`HasType`) and **typed** definitional equality (`IsDefEq`, $\Gamma \vdash e_1 \equiv e_2 : A$) with $\beta, \zeta, \delta, \eta$, proof irrelevance, Quotient computation, mutual $\iota$-reduction, structure projections and $\eta$, `Nat` literal reductions, and semantic subsingleton elimination.
- [`ConLean/Consistency.lean`](ConLean/Consistency.lean) — Definitions of `ConLean`, `ConLeanPure`, and `ConLeanBounded k`, monotonicity (`conLean_implies_bounded`), full prelude well-formedness proofs, sample object-level derivations, and exploit-rejection proofs (`unsoundTwoPoly_rejected`).
- [`ConLean/Tests.lean`](ConLean/Tests.lean) — Formal stress tests directly against `HasType`/`IsDefEq`/`InductiveBlockWF` (mutual `Even`/`Odd` + mutual $\iota$-reduction, dependent `Sigma` projections & structure $\eta$, higher-order `Acc` subsingleton elimination, derived K-reduction on `Eq.rec`, and negative-inductive rejection).

### Real-Lean End-to-End Testing (`conlean-check`)
- [`ConLean/Checker.lean`](ConLean/Checker.lean) — Standalone executable type checker faithfully implementing `ConLean`'s kernel rules (without calling Lean's C++ kernel).
- [`ConLean/Bridge.lean`](ConLean/Bridge.lean) — Translates real elaborated Lean 4 declarations directly from `Lean.Environment` into `ConLean` and checks them transitively.
- [`ConLean/BigExamples.lean`](ConLean/BigExamples.lean) & [`Main.lean`](Main.lean) — Runs real Lean 4 examples (Diaconescu's theorem, `Nat` arithmetic, `List.reverse_reverse`, indexed `Vec`, mutual `Even`/`Odd`, `Sigma` structure $\eta$, `Quot` unordered pairs, `Acc`) plus Lean 4's real `Init` standard library through `ConLean.Checker`.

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
