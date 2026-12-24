# ConLean

A formal specification of Lean 4's core kernel type theory and its consistency statement `ConLean : Prop`, written directly in Lean 4.

## Overview

- [`ConLean/Level.lean`](ConLean/Level.lean) — Universe level algebra (`zero`, `succ`, `max`, `imax`, `param`), semantic equivalence/ordering, positivity (`IsPos`), and derivation-wide universe bounds (`Bounded`).
- [`ConLean/Expr.lean`](ConLean/Expr.lean) — De Bruijn kernel expressions (`bvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`, `proj`, `lit`) and simultaneous substitution.
- [`ConLean/Env.lean`](ConLean/Env.lean) — Declarations (`defnDecl`, `opaqueDecl`, `quotDecl`, `inductDecl`), strictly positive mutual inductive families with recursor generation, and Lean 4's standard prelude (`False`, `Iff`, `Eq`, `Nonempty`, `Nat`, `Quot`, `propext`, `Quot.sound`, `Classical.choice`).
- [`ConLean/Kernel.lean`](ConLean/Kernel.lean) — Typing (`HasType`) and **typed** definitional equality (`IsDefEq`, $\Gamma \vdash e_1 \equiv e_2 : A$) with $\beta, \zeta, \delta, \eta$, proof irrelevance, Quotient computation, mutual $\iota$-reduction, structure projections and $\eta$, `Nat` literal reductions, and semantic subsingleton elimination.
- [`ConLean/Consistency.lean`](ConLean/Consistency.lean) — Definitions of `ConLean`, `ConLeanPure`, and `ConLeanBounded k`, monotonicity (`conLean_implies_bounded`), full prelude well-formedness proofs, sample object-level derivations, and exploit-rejection proofs (`unsoundTwoPoly_rejected`).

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
```
