import ConLean.Bridge

/-! # Real, Big Lean 4 Examples Checked End-to-End Through `ConLean`

Every definition, inductive type, structure, quotient, and theorem below is written in
normal Lean 4 syntax, elaborated by Lean 4.35, then extracted directly from Lean's real
`Lean.Environment`, translated into `ConLean.Decl` / `ConLean.VExpr` / `ConLean.VLevel`,
and checked from scratch by `ConLean.Checker` (with zero calls to Lean's C++ kernel!).
-/

namespace BigExamples

/-! ## 1. Arithmetic & Induction on `Nat` -/

def myAdd (m n : Nat) : Nat :=
  Nat.rec m (fun _ ih => Nat.succ ih) n

def myMul (m n : Nat) : Nat :=
  Nat.rec 0 (fun _ ih => myAdd ih m) n

theorem myAdd_zero (n : Nat) : myAdd n 0 = n := rfl

theorem zero_myAdd (n : Nat) : myAdd 0 n = n :=
  Nat.rec rfl (fun _ ih => Eq.rec (motive := fun x _ => Nat.succ (myAdd 0 _) = Nat.succ x) rfl ih) n

theorem myAdd_succ (m n : Nat) : myAdd m (Nat.succ n) = Nat.succ (myAdd m n) := rfl

theorem succ_myAdd (m n : Nat) : myAdd (Nat.succ m) n = Nat.succ (myAdd m n) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem myAdd_assoc (a b c : Nat) : myAdd (myAdd a b) c = myAdd a (myAdd b c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem myAdd_comm (a b : Nat) : myAdd a b = myAdd b a := by
  induction b with
  | zero => exact (zero_myAdd a).symm
  | succ k ih =>
      rw [myAdd_succ, ih, succ_myAdd]

theorem myMul_add (a b c : Nat) : myMul a (myAdd b c) = myAdd (myMul a b) (myMul a c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
      show myAdd (myMul a (myAdd b k)) a = myAdd (myMul a b) (myAdd (myMul a k) a)
      rw [ih, myAdd_assoc]

theorem myAdd_lit_compute : myAdd 3 4 = 7 := rfl

/-! ## 2. Polymorphic `MyList` with `append`, `reverse`, `map`, and Induction Proofs -/

inductive MyList (α : Type u) : Type u
  | nil : MyList α
  | cons : α → MyList α → MyList α

def MyList.append {α : Type u} : MyList α → MyList α → MyList α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (xs.append ys)

def MyList.reverse {α : Type u} : MyList α → MyList α
  | .nil => .nil
  | .cons x xs => xs.reverse.append (.cons x .nil)

def MyList.map {α : Type u} {β : Type v} (f : α → β) : MyList α → MyList β
  | .nil => .nil
  | .cons x xs => .cons (f x) (xs.map f)

theorem MyList.append_nil {α : Type u} (xs : MyList α) : xs.append .nil = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (MyList.cons x) ih

theorem MyList.append_assoc {α : Type u} (xs ys zs : MyList α) :
    (xs.append ys).append zs = xs.append (ys.append zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (MyList.cons x) ih

theorem MyList.reverse_append {α : Type u} (xs ys : MyList α) :
    (xs.append ys).reverse = ys.reverse.append xs.reverse := by
  induction xs with
  | nil => exact (MyList.append_nil ys.reverse).symm
  | cons x xs ih =>
      show ((xs.append ys).reverse).append (.cons x .nil) =
        ys.reverse.append (xs.reverse.append (.cons x .nil))
      rw [ih, MyList.append_assoc]

theorem MyList.reverse_reverse {α : Type u} (xs : MyList α) :
    xs.reverse.reverse = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      show (xs.reverse.append (.cons x .nil)).reverse = .cons x xs
      rw [MyList.reverse_append, ih]
      rfl

theorem MyList.map_map {α : Type u} {β : Type v} {γ : Type w}
    (g : β → γ) (f : α → β) (xs : MyList α) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (MyList.cons (g (f x))) ih

/-! ## 3. Indexed Vector Family `MyVec` -/

inductive MyVec (α : Type u) : Nat → Type u
  | nil : MyVec α 0
  | cons : {n : Nat} → α → MyVec α n → MyVec α (Nat.succ n)

def MyVec.head {α : Type u} {n : Nat} : MyVec α (Nat.succ n) → α
  | .cons x _ => x

def MyVec.map {α : Type u} {β : Type v} (f : α → β) : {n : Nat} → MyVec α n → MyVec β n
  | _, .nil => .nil
  | _, .cons x xs => .cons (f x) (xs.map f)

theorem MyVec.head_map {α : Type u} {β : Type v} (f : α → β) {n : Nat} (v : MyVec α (Nat.succ n)) :
    (v.map f).head = f v.head := by
  cases v with
  | cons x xs => rfl

/-! ## 4. Mutual Inductive `Even` / `Odd` -/

mutual
  inductive MyEven : Type
    | zero : MyEven
    | succ : MyOdd → MyEven
  inductive MyOdd : Type
    | succ : MyEven → MyOdd
end

noncomputable def myEvenSize : MyEven → Nat :=
  MyEven.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    0 (fun _ ih => Nat.succ ih) (fun _ ih => Nat.succ ih)

theorem myEvenSize_two : myEvenSize (.succ (.succ .zero)) = 2 := rfl

/-! ## 5. Dependent Structure `MySigma` with Projections & Structure η -/

structure MySigma (α : Type u) (β : α → Type v) : Type (max u v) where
  fst : α
  snd : β fst

theorem mySigma_eta {α : Type u} {β : α → Type v} (s : MySigma α β) :
    s = MySigma.mk s.fst s.snd := rfl

theorem mySigma_proj_red {α : Type u} {β : α → Type v} (a : α) (b : β a) :
    (MySigma.mk a b).snd = b := rfl

/-! ## 6. Higher-Order Indexed `Prop` Inductive (`MyAcc`) & Subsingleton Large Elimination -/

inductive MyAcc {α : Sort u} (r : α → α → Prop) : α → Prop
  | intro (x : α) (h : ∀ y, r y x → MyAcc r y) : MyAcc r x

noncomputable def myAccRec {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (step : ∀ x, (∀ y, r y x → C y) → C x) {x : α} (a : MyAcc r x) : C x :=
  MyAcc.rec (motive := fun x _ => C x) (fun x _ ih => step x ih) a

/-! ## 7. Quotients (`Sym2`: Unordered Pairs) with `Quot.lift`, `Quot.sound`, `Quot.ind` -/

structure MyPair (α : Type u) : Type u where
  fst : α
  snd : α

inductive SymRel {α : Type u} : MyPair α → MyPair α → Prop
  | refl (p : MyPair α) : SymRel p p
  | swap (a b : α) : SymRel ⟨a, b⟩ ⟨b, a⟩

def MySym2 (α : Type u) : Type u := Quot (@SymRel α)

def MySym2.mk {α : Type u} (a b : α) : MySym2 α := Quot.mk SymRel ⟨a, b⟩

theorem MySym2.mk_symm {α : Type u} (a b : α) : MySym2.mk a b = MySym2.mk b a :=
  Quot.sound (SymRel.swap a b)

def MySym2.sum (s : MySym2 Nat) : Nat :=
  Quot.lift (fun p => myAdd p.fst p.snd)
    (fun _ _ h => by
      cases h with
      | refl _ => rfl
      | swap a b => exact myAdd_comm a b)
    s

theorem MySym2.sum_mk (a b : Nat) : MySym2.sum (MySym2.mk a b) = myAdd a b := rfl

/-! ## 8. Diaconescu's Theorem: `p ∨ ¬ p` from ONLY `propext`, `Quot.sound`, `Classical.choice`! -/

inductive MyBool : Type
  | ff : MyBool
  | tt : MyBool

inductive MyOr (a b : Prop) : Prop
  | inl (h : a) : MyOr a b
  | inr (h : b) : MyOr a b

def MyNot (a : Prop) : Prop := a → False

theorem myBool_ff_ne_tt (h : MyBool.ff = MyBool.tt) : False :=
  Eq.rec (motive := fun b _ => MyBool.rec True False b) True.intro h

/-- Diaconescu's proof of Excluded Middle using all 3 Lean axioms (`propext`, `Quot.sound`, `Classical.choice`). -/
theorem diaconescu_em (p : Prop) : MyOr p (MyNot p) := by
  let U (x : MyBool) : Prop := x = MyBool.tt ∨ p
  let V (x : MyBool) : Prop := x = MyBool.ff ∨ p
  have exU : Nonempty { x : MyBool // U x } := ⟨⟨MyBool.tt, Or.inl rfl⟩⟩
  have exV : Nonempty { x : MyBool // V x } := ⟨⟨MyBool.ff, Or.inl rfl⟩⟩
  let u : MyBool := (Classical.choice exU).val
  let v : MyBool := (Classical.choice exV).val
  have hu : U u := (Classical.choice exU).property
  have hv : V v := (Classical.choice exV).property
  have huv : p → u = v := fun hp => by
    have hUV : U = V := funext fun x => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
    have hSub : ({ x : MyBool // U x }) = ({ x : MyBool // V x }) := congrArg Subtype hUV
    -- Transport `Classical.choice exU` across `hUV`
    revert exU exV u v hu hv
    rw [hUV]
    intro _ _ _ _ _ _
    rfl
  cases hu with
  | inr hp => exact MyOr.inl hp
  | inl hut =>
      cases hv with
      | inr hp => exact MyOr.inl hp
      | inl hvf =>
          apply MyOr.inr
          intro hp
          have hEq : MyBool.tt = MyBool.ff := hut.symm.trans ((huv hp).trans hvf)
          exact myBool_ff_ne_tt hEq.symm

end BigExamples

/-! ## Run the Real Lean 4 → `ConLean` Checker at Elaboration Time! -/

section RunBridge

open Lean Elab Command ConLean.Bridge

#eval show CommandElabM Unit from do
  let env ← getEnv
  let targets : List Name :=
    [ ``BigExamples.myAdd_zero
    , ``BigExamples.zero_myAdd
    , ``BigExamples.myAdd_assoc
    , ``BigExamples.myAdd_comm
    , ``BigExamples.myMul_add
    , ``BigExamples.myAdd_lit_compute
    , ``BigExamples.MyList.reverse_reverse
    , ``BigExamples.MyList.map_map
    , ``BigExamples.MyVec.head_map
    , ``BigExamples.myEvenSize_two
    , ``BigExamples.mySigma_eta
    , ``BigExamples.mySigma_proj_red
    , ``BigExamples.myAccRec
    , ``BigExamples.MySym2.mk_symm
    , ``BigExamples.MySym2.sum_mk
    , ``BigExamples.diaconescu_em ]
  let rep := checkRealLeanDecls env targets
  IO.println s!"=== ConLean Real-Lean Verification Report ==="
  IO.println s!"Checked declarations (including all transitive deps): {rep.checkedCount}"
  IO.println s!"Failures: {rep.failures.length}"
  for (name, err) in rep.failures do
    IO.println s!"  FAIL {name}: {err}"
  if !rep.failures.isEmpty then
    throwError s!"ConLean checker reported {rep.failures.length} failure(s)"

end RunBridge
