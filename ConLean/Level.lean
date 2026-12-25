namespace ConLean

/-- Universe level expressions in Lean 4's kernel. -/
inductive VLevel where
  | zero : VLevel
  | succ : VLevel → VLevel
  | max : VLevel → VLevel → VLevel
  | imax : VLevel → VLevel → VLevel
  | param : String → VLevel
  deriving Repr, DecidableEq, BEq, Hashable

namespace VLevel

/-- Semantic evaluation of a universe level under a valuation of level parameters.
    `imax u v = 0` when `v = 0` (impredicative `Prop`), and `max u v` otherwise. -/
def eval (val : String → Nat) : VLevel → Nat
  | .zero => 0
  | .succ l => l.eval val + 1
  | .max l₁ l₂ => Nat.max (l₁.eval val) (l₂.eval val)
  | .imax l₁ l₂ =>
      let v₂ := l₂.eval val
      if v₂ = 0 then 0 else Nat.max (l₁.eval val) v₂
  | .param name => val name

/-- Semantic equivalence of universe levels (exact Lean 4 kernel specification). -/
def Equiv (l₁ l₂ : VLevel) : Prop :=
  ∀ val, l₁.eval val = l₂.eval val

/-- Semantic ordering of universe levels. -/
def Le (l₁ l₂ : VLevel) : Prop :=
  ∀ val, l₁.eval val ≤ l₂.eval val

/-- Semantic zero: `l` evaluates to `0` (`Prop`) under every valuation. -/
def IsZero (l : VLevel) : Prop :=
  ∀ val, l.eval val = 0

/-- Semantic strict positivity: `l` never evaluates to `0` (i.e. always `Type _`, never `Prop`). -/
def IsPos (l : VLevel) : Prop :=
  ∀ val, 0 < l.eval val

/-- Semantic universe-height bound: when `bound = some k`, `l` evaluates strictly below `k`
    for every valuation into `< k`. When `bound = none`, no bound is imposed. -/
def Bounded (bound : Option Nat) (l : VLevel) : Prop :=
  match bound with
  | none => True
  | some k => ∀ val, (∀ x, val x < k) → l.eval val < k

/-- A universe level is well-formed in `lparams` if all parameter references are bound. -/
inductive WF (lparams : List String) : VLevel → Prop where
  | zero : WF lparams .zero
  | succ {l} : WF lparams l → WF lparams (.succ l)
  | max {l₁ l₂} : WF lparams l₁ → WF lparams l₂ → WF lparams (.max l₁ l₂)
  | imax {l₁ l₂} : WF lparams l₁ → WF lparams l₂ → WF lparams (.imax l₁ l₂)
  | param {name} : name ∈ lparams → WF lparams (.param name)

/-- Well-formedness combined with an optional universe-height bound. -/
def Valid (bound : Option Nat) (lparams : List String) (l : VLevel) : Prop :=
  l.WF lparams ∧ l.Bounded bound

/-- Look up a universe parameter in parallel lists `(lparams, args)`. -/
def lookupParam : List String → List VLevel → String → VLevel
  | p :: ps, a :: as, x => if p == x then a else lookupParam ps as x
  | _, _, x => .param x

/-- Instantiate universe parameters `lparams` with `args`. -/
def inst (lparams : List String) (args : List VLevel) : VLevel → VLevel
  | .zero => .zero
  | .succ l => .succ (l.inst lparams args)
  | .max l₁ l₂ => .max (l₁.inst lparams args) (l₂.inst lparams args)
  | .imax l₁ l₂ => .imax (l₁.inst lparams args) (l₂.inst lparams args)
  | .param name => lookupParam lparams args name

/-- `one = succ zero` (corresponds to `Type 0 = Sort 1`). -/
def one : VLevel := .succ .zero

/-- `two = succ (succ zero)` (corresponds to `Type 1 = Sort 2`). -/
def two : VLevel := .succ (.succ .zero)

theorem Equiv.refl (l : VLevel) : Equiv l l := fun _ => rfl

theorem Equiv.symm {l₁ l₂ : VLevel} (h : Equiv l₁ l₂) : Equiv l₂ l₁ :=
  fun val => (h val).symm

theorem Equiv.trans {l₁ l₂ l₃ : VLevel} (h₁ : Equiv l₁ l₂) (h₂ : Equiv l₂ l₃) : Equiv l₁ l₃ :=
  fun val => (h₁ val).trans (h₂ val)

theorem IsZero.zero : IsZero .zero := fun _ => rfl

theorem IsPos.succ (l : VLevel) : IsPos (.succ l) := fun _ => Nat.succ_pos _

theorem Le.refl (l : VLevel) : Le l l := fun _ => Nat.le_refl _

theorem Le.zero (l : VLevel) : Le .zero l := fun _ => Nat.zero_le _

/-- Pointwise universe level equivalence for lists of levels. -/
def ListEquiv : List VLevel → List VLevel → Prop
  | [], [] => True
  | l₁ :: ls₁, l₂ :: ls₂ => Equiv l₁ l₂ ∧ ListEquiv ls₁ ls₂
  | _, _ => False

theorem ListEquiv.refl : ∀ ls, ListEquiv ls ls
  | [] => trivial
  | l :: ls => ⟨Equiv.refl l, ListEquiv.refl ls⟩

theorem ListEquiv.symm : ∀ {ls₁ ls₂}, ListEquiv ls₁ ls₂ → ListEquiv ls₂ ls₁
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨h.symm, hs.symm⟩

theorem ListEquiv.trans : ∀ {ls₁ ls₂ ls₃}, ListEquiv ls₁ ls₂ → ListEquiv ls₂ ls₃ → ListEquiv ls₁ ls₃
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h₁, hs₁⟩, ⟨h₂, hs₂⟩ => ⟨h₁.trans h₂, hs₁.trans hs₂⟩

end VLevel
end ConLean
