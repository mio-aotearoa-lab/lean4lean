import ConLean.Level

namespace ConLean

/-- Primitive literals in Lean 4's kernel (`Nat` and `String` literals). -/
inductive VLiteral where
  | natVal : Nat → VLiteral
  | strVal : String → VLiteral
  deriving Repr, DecidableEq, BEq, Hashable

/-- Core Lean 4 kernel expressions using de Bruijn indices for bound variables.
    Covers every typing-relevant constructor of Lean 4's `Lean.Expr`:
    `bvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`, `proj`, and `lit`. -/
inductive VExpr where
  /-- Bound variable (de Bruijn index, 0 = innermost binder). -/
  | bvar : Nat → VExpr
  /-- Universe sort: `sort .zero` is `Prop`, `sort (.succ u)` is `Type u`. -/
  | sort : VLevel → VExpr
  /-- Reference to a global declaration instantiated at universe levels `levels`. -/
  | const : String → List VLevel → VExpr
  /-- Function application `f a`. -/
  | app : VExpr → VExpr → VExpr
  /-- Lambda abstraction `fun (_ : ty) => body`. -/
  | lam : VExpr → VExpr → VExpr
  /-- Dependent product `∀ (_ : ty), body`. -/
  | forallE : VExpr → VExpr → VExpr
  /-- Local let-binding `let _ : ty := val; body`. -/
  | letE : VExpr → VExpr → VExpr → VExpr
  /-- Primitive structure projection `s.idx` for structure type `structName`. -/
  | proj : String → Nat → VExpr → VExpr
  /-- Primitive literal (`Nat` or `String`). -/
  | lit : VLiteral → VExpr
  deriving Repr, DecidableEq, BEq, Hashable

namespace VExpr

/-- Shift all free de Bruijn indices `≥ cutoff` up by `n`. -/
def liftN (n cutoff : Nat) : VExpr → VExpr
  | .bvar i => if i < cutoff then .bvar i else .bvar (i + n)
  | .sort u => .sort u
  | .const name ls => .const name ls
  | .app f a => .app (f.liftN n cutoff) (a.liftN n cutoff)
  | .lam ty body => .lam (ty.liftN n cutoff) (body.liftN n (cutoff + 1))
  | .forallE ty body => .forallE (ty.liftN n cutoff) (body.liftN n (cutoff + 1))
  | .letE ty val body =>
      .letE (ty.liftN n cutoff) (val.liftN n cutoff) (body.liftN n (cutoff + 1))
  | .proj s i e => .proj s i (e.liftN n cutoff)
  | .lit l => .lit l

/-- Shift all free de Bruijn indices up by 1 (weakening under one binder). -/
abbrev lift (e : VExpr) : VExpr := e.liftN 1 0

/-- Substitute `arg` for de Bruijn index `k` in `e`, shifting indices `> k` down by 1. -/
def substAt (e : VExpr) (k : Nat) (arg : VExpr) : VExpr :=
  match e with
  | .bvar i =>
      if i < k then .bvar i
      else if i == k then arg.liftN k 0
      else .bvar (i - 1)
  | .sort u => .sort u
  | .const name ls => .const name ls
  | .app f a => .app (f.substAt k arg) (a.substAt k arg)
  | .lam ty body => .lam (ty.substAt k arg) (body.substAt (k + 1) arg)
  | .forallE ty body => .forallE (ty.substAt k arg) (body.substAt (k + 1) arg)
  | .letE ty val body =>
      .letE (ty.substAt k arg) (val.substAt k arg) (body.substAt (k + 1) arg)
  | .proj s i x => .proj s i (x.substAt k arg)
  | .lit l => .lit l

/-- Instantiate the innermost binder (`bvar 0`) of `body` with `arg`. -/
abbrev inst (body arg : VExpr) : VExpr := body.substAt 0 arg

/-- Simultaneous substitution of `vals = [v₀, ..., v_{n-1}]` (outermost first) for
    de Bruijn indices `depth + n - 1` down to `depth`, shifting indices `≥ depth + n`
    down by `n` and leaving inner binders `0 .. depth - 1` intact. -/
def substOuter (depth : Nat) (vals : List VExpr) (e : VExpr) : VExpr :=
  let n := vals.length
  match e with
  | .bvar i =>
      if i < depth then .bvar i
      else if i < depth + n then
        match vals[depth + n - 1 - i]? with
        | some v => v.liftN depth 0
        | none => .bvar i
      else .bvar (i - n)
  | .sort u => .sort u
  | .const name ls => .const name ls
  | .app f a => .app (substOuter depth vals f) (substOuter depth vals a)
  | .lam ty body => .lam (substOuter depth vals ty) (substOuter (depth + 1) vals body)
  | .forallE ty body => .forallE (substOuter depth vals ty) (substOuter (depth + 1) vals body)
  | .letE ty val body =>
      .letE (substOuter depth vals ty) (substOuter depth vals val) (substOuter (depth + 1) vals body)
  | .proj s i x => .proj s i (substOuter depth vals x)
  | .lit l => .lit l

/-- Instantiate universe parameters `lparams` with `args` throughout an expression. -/
def instLevels (lparams : List String) (args : List VLevel) : VExpr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort (u.inst lparams args)
  | .const name ls => .const name (ls.map (VLevel.inst lparams args))
  | .app f a => .app (f.instLevels lparams args) (a.instLevels lparams args)
  | .lam ty body => .lam (ty.instLevels lparams args) (body.instLevels lparams args)
  | .forallE ty body => .forallE (ty.instLevels lparams args) (body.instLevels lparams args)
  | .letE ty val body =>
      .letE (ty.instLevels lparams args) (val.instLevels lparams args) (body.instLevels lparams args)
  | .proj s i e => .proj s i (e.instLevels lparams args)
  | .lit l => .lit l

/-- Check whether any constant name in `targets` occurs anywhere in the expression
    (including as a projection's `structName`). -/
def containsAnyConst (targets : List String) : VExpr → Bool
  | .bvar _ => false
  | .sort _ => false
  | .const name _ => targets.contains name
  | .app f a => f.containsAnyConst targets || a.containsAnyConst targets
  | .lam ty body => ty.containsAnyConst targets || body.containsAnyConst targets
  | .forallE ty body => ty.containsAnyConst targets || body.containsAnyConst targets
  | .letE ty val body =>
      ty.containsAnyConst targets || val.containsAnyConst targets || body.containsAnyConst targets
  | .proj s _ e => targets.contains s || e.containsAnyConst targets
  | .lit _ => false

/-- `Prop` (`Sort 0`). -/
abbrev prop : VExpr := .sort .zero

/-- `Type 0` (`Sort 1`). -/
abbrev type0 : VExpr := .sort .one

/-- Non-dependent function arrow `A → B` (lifts `B` over the binder). -/
abbrev arrow (A B : VExpr) : VExpr := .forallE A B.lift

/-- Multi-argument application `f a₁ ... aₙ`. -/
def apps (f : VExpr) (args : List VExpr) : VExpr :=
  args.foldl .app f

/-- Exact Lean 4 kernel expansion of a `String` literal:
    `String.ofList [Char.ofNat c₀, Char.ofNat c₁, ...]`. -/
def expandStrLit (s : String) : VExpr :=
  let charTy := VExpr.const "Char" []
  let nilChar := VExpr.app (.const "List.nil" [.zero]) charTy
  let charList := s.toList.foldr (fun c acc =>
    VExpr.apps (.const "List.cons" [.zero])
      [charTy, .app (.const "Char.ofNat" []) (.lit (.natVal c.toNat)), acc]) nilChar
  .app (.const "String.ofList" []) charList

/-- Wrap a body in a list of `forallE` binders (outermost first). -/
def foralls (tys : List VExpr) (body : VExpr) : VExpr :=
  tys.foldr .forallE body

/-- Wrap a body in a list of `lam` binders (outermost first). -/
def lams (tys : List VExpr) (body : VExpr) : VExpr :=
  tys.foldr .lam body

/-- List of de Bruijn variables `[bvar (n - 1), ..., bvar 0]`. -/
def bvarRange (n : Nat) : List VExpr :=
  (List.range n).reverse.map .bvar

/-- List of de Bruijn variables `[bvar (offset + n - 1), ..., bvar offset]`. -/
def bvarRangeShift (n offset : Nat) : List VExpr :=
  (List.range n).reverse.map (fun i => .bvar (i + offset))

theorem liftN_zero (cutoff : Nat) : ∀ (e : VExpr), e.liftN 0 cutoff = e
  | .bvar i => by simp [liftN]
  | .sort _ => rfl
  | .const _ _ => rfl
  | .app f a => by simp [liftN, liftN_zero cutoff f, liftN_zero cutoff a]
  | .lam ty body => by simp [liftN, liftN_zero cutoff ty, liftN_zero (cutoff + 1) body]
  | .forallE ty body => by simp [liftN, liftN_zero cutoff ty, liftN_zero (cutoff + 1) body]
  | .letE ty val body => by
      simp [liftN, liftN_zero cutoff ty, liftN_zero cutoff val, liftN_zero (cutoff + 1) body]
  | .proj _ _ e => by simp [liftN, liftN_zero cutoff e]
  | .lit _ => rfl

theorem substAt_liftN_succ (arg : VExpr) :
    ∀ (n c k : Nat) (e : VExpr), c ≤ k → k ≤ c + n →
      (e.liftN (n + 1) c).substAt k arg = e.liftN n c
  | n, c, k, .bvar i, hck, hkn => by
      unfold liftN
      split
      · rename_i h
        have h1 : i < k := by omega
        simp [substAt, h1]
      · rename_i h
        have h1 : ¬ (i + (n + 1) < k) := by omega
        have h2 : (i + (n + 1) == k) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp [substAt, h1, h2]
  | _, _, _, .sort _, _, _ => rfl
  | _, _, _, .const _ _, _, _ => rfl
  | n, c, k, .app f a, hck, hkn => by
      simp [liftN, substAt, substAt_liftN_succ arg n c k f hck hkn,
        substAt_liftN_succ arg n c k a hck hkn]
  | n, c, k, .lam ty body, hck, hkn => by
      simp [liftN, substAt, substAt_liftN_succ arg n c k ty hck hkn,
        substAt_liftN_succ arg n (c + 1) (k + 1) body (by omega) (by omega)]
  | n, c, k, .forallE ty body, hck, hkn => by
      simp [liftN, substAt, substAt_liftN_succ arg n c k ty hck hkn,
        substAt_liftN_succ arg n (c + 1) (k + 1) body (by omega) (by omega)]
  | n, c, k, .letE ty val body, hck, hkn => by
      simp [liftN, substAt, substAt_liftN_succ arg n c k ty hck hkn,
        substAt_liftN_succ arg n c k val hck hkn,
        substAt_liftN_succ arg n (c + 1) (k + 1) body (by omega) (by omega)]
  | n, c, k, .proj _ _ e, hck, hkn => by
      simp [liftN, substAt, substAt_liftN_succ arg n c k e hck hkn]
  | _, _, _, .lit _, _, _ => rfl

theorem substAt_liftN_one (arg : VExpr) (k : Nat) (e : VExpr) :
    (e.liftN 1 k).substAt k arg = e := by
  rw [substAt_liftN_succ arg 0 k k e (Nat.le_refl _) (Nat.le_refl _), liftN_zero]

theorem inst_lift (e arg : VExpr) : e.lift.inst arg = e :=
  substAt_liftN_one arg 0 e

end VExpr
end ConLean
