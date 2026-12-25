import ConLean.GodelWall

namespace ConLean.FiniteUniv

open ConLean.GodelWall ConLean.GodelWall.ZFSet

/-! # Fixed Finite-Universe Consistency (`k = 1, 2, 3, ...`) via Grothendieck Towers

By Gödel's Second Incompleteness Theorem, Lean 4 cannot unconditionally prove `ConLean`
(`bound = none`) or `∀ k : Nat, ConLeanBounded k`.

However, for **each concrete finite universe bound** `k = 1, 2, 3, ...`, Lean 4 *can*
unconditionally prove consistency (using zero extra axioms and zero `sorry`!) by building
a `k`-level Grothendieck universe tower inside `ZFSet.{k} : Type (k + 1)`:

- `FinUnivTower.base : FinUnivTower.{0} 0` (in `Type 1`)
- `FinUnivTower.succ : FinUnivTower.{u} k → FinUnivTower.{u + 1} (k + 1)` (bumps universe by 1!)
- `tower1 := base.succ` (in `Type 2`) → proves `ConLeanBoundedDefs 1`
- `tower2 := tower1.succ` (in `Type 3`) → proves `ConLeanBoundedDefs 2`
- `tower3 := tower2.succ` (in `Type 4`) → proves `ConLeanBoundedDefs 3`
- `tower4 := tower3.succ` (in `Type 5`) → proves `ConLeanBoundedDefs 4`

This covers:
- Full universe polymorphism (`lparams`, `zero`, `succ`, `max`, `imax`, `VLevel.inst`, `VLevel.Equiv`)
- All 5 Lean 4 prelude inductives (`False`, `Iff`, `Eq`, `Nonempty`, `Nat`) + their recursors,
  `Iff`/`Nonempty` projections (`proj`, `proj_prop`, `proj_red`), `Nat` literals (`natLit`,
  `nat_lit_zero`, `nat_lit_succ`), and ι-reduction
- All 4 Quotient primitives (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) + `quot_red`
- All 3 foundational Lean 4 axioms (`propext`, `Quot.sound`, `Classical.choice`)
- Arbitrary chains of universe-polymorphic `defnDecl` and `opaqueDecl` extensions

*(Note: Extending this further to arbitrary user-defined mutual indexed inductive blocks
`inductDecl` beyond the 5 prelude inductives is the remaining W-type/Knaster-Tarski step
for full `ConLeanBounded k`.)*
-/

/-! ## Part 1: Bounded-Universe Core Fragment (`ConLeanBoundedDefs k`) -/

/-- Valid extension steps using transparent definitions (`defnDecl`) and opaque definitions
    (`opaqueDecl`) over Lean 4's full prelude (all 5 prelude inductives + `Quot` +
    `propext`, `Quot.sound`, `Classical.choice`), with all universe levels bounded `< k`. -/
inductive ValidDefStep (bound : Option Nat) : Env → Decl → Prop where
  | defn {env name lparams ty val u} :
      env.containsName name = false →
      lparams.Nodup →
      HasType bound env lparams [] ty (.sort u) →
      HasType bound env lparams [] val ty →
      ValidDefStep bound env (.defnDecl name lparams ty val)
  | opaque {env name lparams ty val u} :
      env.containsName name = false →
      lparams.Nodup →
      HasType bound env lparams [] ty (.sort u) →
      HasType bound env lparams [] val ty →
      ValidDefStep bound env (.opaqueDecl name lparams ty val)

/-- Environments extending `Prelude.leanPreludeEnv` by valid definitions and opaques
    under universe bound `some k`. -/
inductive ExtendsLeanBoundedDefs (k : Nat) : Env → Prop where
  | refl : ExtendsLeanBoundedDefs k Prelude.leanPreludeEnv
  | step {env d} :
      ExtendsLeanBoundedDefs k env →
      ValidDefStep (some k) env d →
      ExtendsLeanBoundedDefs k (d :: env)

/-- Consistency of Lean 4's full prelude (`False`, `Iff`, `Eq`, `Nonempty`, `Nat`, `Quot`,
    `propext`, `Quot.sound`, `Classical.choice`) plus arbitrary universe-polymorphic
    definitions and opaques, with all universe levels strictly below `k`. -/
def ConLeanBoundedDefs (k : Nat) : Prop :=
  ¬ ∃ (env : Env) (lparams : List String) (proof : VExpr),
    ExtendsLeanBoundedDefs k env ∧
    lparams.Nodup ∧
    HasType (some k) env lparams [] proof (.const "False" [])

/-- Every `ExtendsLeanBoundedDefs k` environment is also an `ExtendsLeanBounded k` environment. -/
theorem ExtendsLeanBoundedDefs.toExtendsLeanBounded {k env}
    (h : ExtendsLeanBoundedDefs k env) : ExtendsLeanBounded k env := by
  induction h with
  | refl => exact .refl
  | step _ hs ih =>
      cases hs with
      | defn h1 h2 h3 h4 => exact .step ih (.defn h1 h2 h3 h4)
      | «opaque» h1 h2 h3 h4 => exact .step ih (.opaque h1 h2 h3 h4)

/-- Full `ConLeanBounded k` immediately implies `ConLeanBoundedDefs k`. -/
theorem conLeanBounded_implies_defs {k : Nat} (h : ConLeanBounded k) : ConLeanBoundedDefs k := by
  rintro ⟨env, lparams, proof, hExt, hNodup, hTy⟩
  exact h ⟨env, lparams, proof, hExt.toExtendsLeanBounded, hNodup, hTy⟩

/-! ## Part 2: Set-Theoretic Constructions in `ZFSet.{u}`

We add comprehension (`sep`), `Nat` (`natCode`, `natSet`), Quotients (`SemRel`, `EqvGenR`,
`qClass`, `rawQuot`, `zQuot`, `zQuotMk`, `zQuotLift`), `Classical.choice` (`zChoice`),
and `Nat.rec` (`zNatRec`, `zNatRecVal`), with unconditional `ZFSet.lift` preservation!
-/

namespace SetOps

/-- Comprehension `{ x ∈ᶻ A | P x }` inside `ZFSet.{u}`. -/
noncomputable def sep.{u} (A : ZFSet.{u}) (P : ZFSet.{u} → Prop) : ZFSet.{u} :=
  ofFamily { x : dom A // P (domVal A x) } (fun s => domVal A s.val)

theorem mem_sep.{u} {A : ZFSet.{u}} {P : ZFSet.{u} → Prop} {z : ZFSet.{u}} :
    z ∈ᶻ sep A P ↔ z ∈ᶻ A ∧ P z := by
  rw [sep, mem_ofFamily]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨mem_iff_exists_dom.mpr ⟨x, rfl⟩, hx⟩
  · rintro ⟨hz, hP⟩
    obtain ⟨x, rfl⟩ := mem_iff_exists_dom.mp hz
    exact ⟨⟨x, hP⟩, rfl⟩

theorem lift_sep.{u} (A : ZFSet.{u}) (P : ZFSet.{u} → Prop) (P' : ZFSet.{u + 1} → Prop)
    (hP : ∀ a, a ∈ᶻ A → (P' (ZFSet.lift a) ↔ P a)) :
    ZFSet.lift (sep A P) = sep (ZFSet.lift A) P' := by
  apply ZFSet.ext; intro z
  rw [mem_lift_iff, mem_sep]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sep] at hx
    exact ⟨mem_lift.mpr hx.1, (hP x hx.1).mpr hx.2⟩
  · rintro ⟨hz, hP'⟩
    obtain ⟨x, hx, rfl⟩ := mem_lift_iff.mp hz
    exact ⟨x, mem_sep.mpr ⟨hx, (hP x hx).mp hP'⟩, rfl⟩

theorem pair_ne_one.{u} (a b : ZFSet.{u}) : pair a b ≠ one := by
  intro h
  have hmem : empty.{u} ∈ᶻ pair a b := by rw [h]; exact empty_mem_one
  rw [pair, mem_upair] at hmem
  rcases hmem with hs | hu
  · have : a ∈ᶻ empty.{u} := by rw [hs, mem_singleton]
    exact not_mem_empty _ this
  · have : a ∈ᶻ empty.{u} := by rw [hu, mem_upair]; exact Or.inl rfl
    exact not_mem_empty _ this

theorem falseSet_ne_trueSet.{u} : falseSet.{u} ≠ trueSet.{u} := by
  intro h
  have : one.{u} ∈ᶻ falseSet.{u} := by rw [h]; exact one_mem_trueSet
  exact not_mem_empty _ this

theorem propSet_ne_singleton.{u} (x : ZFSet.{u}) : propSet.{u} ≠ singleton x := by
  intro h
  have h1 := upair_eq_singleton h
  exact falseSet_ne_trueSet (h1.1.trans h1.2.symm)

theorem rawPi_dom_eq.{u} {A₁ A₂ : ZFSet.{u}} {B₁ B₂ : ZFSet.{u} → ZFSet.{u}} {fn : ZFSet.{u}}
    (h1 : fn ∈ᶻ rawPi A₁ B₁) (h2 : fn ∈ᶻ rawPi A₂ B₂) : A₁ = A₂ := by
  rw [mem_rawPi] at h1 h2
  apply ZFSet.ext; intro a
  constructor
  · intro ha
    obtain ⟨b, _, hp, _⟩ := h1.2 a ha
    obtain ⟨a', _, ha', _, heq⟩ := h2.1 _ hp
    obtain ⟨rfl, _⟩ := pair_inj heq
    exact ha'
  · intro ha
    obtain ⟨b, _, hp, _⟩ := h2.2 a ha
    obtain ⟨a', _, ha', _, heq⟩ := h1.1 _ hp
    obtain ⟨rfl, _⟩ := pair_inj heq
    exact ha'

/-- If `rawPi A B` is inhabited by `fn`, then for any `a ∈ᶻ A`, modifying `fn` at `a` to
    return `b ∈ᶻ B a` produces another element of `rawPi A B`. -/
theorem mem_rawPi_update.{u} {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} {fn a b : ZFSet.{u}}
    (hfn : fn ∈ᶻ rawPi A B) (ha : a ∈ᶻ A) (hb : b ∈ᶻ B a) :
    ∃ fn', fn' ∈ᶻ rawPi A B ∧ pair a b ∈ᶻ fn' := by
  open Classical in
  let g : ZFSet.{u} → ZFSet.{u} := fun x => if x = a then b else rawApp fn x
  refine ⟨rawGraph A g, ?_, mem_rawGraph.mpr ⟨a, ha, by simp [g]⟩⟩
  rw [mem_rawPi] at hfn ⊢
  refine ⟨fun z hz => ?_, fun x hx => ?_⟩
  · rw [mem_rawGraph] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨x, g x, hx, ?_, rfl⟩
    by_cases hxa : x = a
    · subst hxa; simp [g, hb]
    · simp only [g, ite_eq_right hxa]
      obtain ⟨y, hy, hm, hu⟩ := hfn.2 x hx
      rw [rawApp_eq_of_unique hm hu]; exact hy
  · refine ⟨g x, ?_, mem_rawGraph.mpr ⟨x, hx, rfl⟩, fun b' hb' => ?_⟩
    · by_cases hxa : x = a
      · subst hxa; simp [g, hb]
      · simp only [g, ite_eq_right hxa]
        obtain ⟨y, hy, hm, hu⟩ := hfn.2 x hx
        rw [rawApp_eq_of_unique hm hu]; exact hy
    · rw [mem_rawGraph] at hb'
      obtain ⟨x', _, heq⟩ := hb'
      obtain ⟨rfl, rfl⟩ := pair_inj heq
      rfl

/-- If two `rawPi`s are equal and inhabited, then they have equal domains and equal fibers! -/
theorem rawPi_eq_inv.{u} {A₁ A₂ : ZFSet.{u}} {B₁ B₂ : ZFSet.{u} → ZFSet.{u}} {fn : ZFSet.{u}}
    (hEq : rawPi A₁ B₁ = rawPi A₂ B₂) (hfn : fn ∈ᶻ rawPi A₁ B₁) :
    A₁ = A₂ ∧ ∀ a, a ∈ᶻ A₁ → B₁ a = B₂ a := by
  have hfn2 : fn ∈ᶻ rawPi A₂ B₂ := hEq ▸ hfn
  have hA : A₁ = A₂ := rawPi_dom_eq hfn hfn2
  refine ⟨hA, fun a ha => ?_⟩
  apply ZFSet.ext; intro b
  constructor
  · intro hb
    obtain ⟨fn', hfn', hp⟩ := mem_rawPi_update hfn ha hb
    rw [hEq, mem_rawPi] at hfn'
    obtain ⟨a', b', _, hb', heq⟩ := hfn'.1 _ hp
    obtain ⟨rfl, rfl⟩ := pair_inj heq
    exact hb'
  · intro hb
    obtain ⟨fn', hfn', hp⟩ := mem_rawPi_update hfn2 (hA ▸ ha) hb
    rw [← hEq, mem_rawPi] at hfn'
    obtain ⟨a', b', _, hb', heq⟩ := hfn'.1 _ hp
    obtain ⟨rfl, rfl⟩ := pair_inj heq
    exact hb'

theorem zPi_eq_inv.{u} {A₁ A₂ : ZFSet.{u}} {B₁ B₂ : ZFSet.{u} → ZFSet.{u}} {fn : ZFSet.{u}}
    (hEq : zPi A₁ B₁ = zPi A₂ B₂) (hNe : zPi A₁ B₁ ≠ trueSet) (hfn : fn ∈ᶻ zPi A₁ B₁) :
    A₁ = A₂ ∧ ∀ a, a ∈ᶻ A₁ → B₁ a = B₂ a := by
  have h1 : ¬ ∀ a, a ∈ᶻ A₁ → B₁ a = trueSet := fun h => hNe (zPi_eq_trueSet_iff.mpr h)
  have h2 : ¬ ∀ a, a ∈ᶻ A₂ → B₂ a = trueSet := fun h => hNe (hEq.trans (zPi_eq_trueSet_iff.mpr h))
  unfold zPi at hEq hfn
  rw [ite_eq_right h1, ite_eq_right h2] at hEq
  rw [ite_eq_right h1] at hfn
  exact rawPi_eq_inv hEq hfn

/-! ### Natural Numbers (`natCode`, `natSet`, `zNatRec`) -/

/-- Pair-encoded natural numbers `natCode n : ZFSet.{u}` (never equal to `one`). -/
noncomputable def natCode.{u} : Nat → ZFSet.{u}
  | 0 => pair empty empty
  | n + 1 => pair one (natCode n)

theorem natCode_ne_one.{u} (n : Nat) : natCode.{u} n ≠ one := by
  cases n <;> exact pair_ne_one _ _

theorem natCode_inj.{u} : ∀ {m n : Nat}, natCode.{u} m = natCode.{u} n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (one_ne_empty (pair_inj h).1.symm)
  | _ + 1, 0, h => False.elim (one_ne_empty (pair_inj h).1)
  | _ + 1, _ + 1, h => congrArg Nat.succ (natCode_inj (pair_inj h).2)

theorem lift_natCode.{u} : ∀ n : Nat, ZFSet.lift (natCode.{u} n) = natCode.{u + 1} n
  | 0 => by simp [natCode, lift_pair, lift_empty]
  | n + 1 => by simp [natCode, lift_pair, lift_one, lift_natCode n]

/-- Set of natural numbers `natSet : ZFSet.{u}` (models `Nat : Type 0`). -/
noncomputable def natSet.{u} : ZFSet.{u} :=
  ofFamily (ULift.{u, 0} Nat) (fun n => natCode n.down)

theorem mem_natSet.{u} {z : ZFSet.{u}} : z ∈ᶻ natSet ↔ ∃ n : Nat, z = natCode n := by
  rw [natSet, mem_ofFamily]
  constructor
  · rintro ⟨⟨n⟩, rfl⟩; exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨⟨n⟩, rfl⟩

theorem lift_natSet.{u} : ZFSet.lift natSet.{u} = natSet.{u + 1} := by
  apply ZFSet.ext; intro z
  rw [mem_lift_iff, mem_natSet]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, rfl⟩ := mem_natSet.mp hx
    exact ⟨n, lift_natCode n⟩
  · rintro ⟨n, rfl⟩
    exact ⟨natCode n, mem_natSet.mpr ⟨n, rfl⟩, (lift_natCode n).symm⟩

theorem isSemType_natSet.{u} : IsSemType natSet.{u} := by
  constructor
  · intro h
    obtain ⟨n, hEq⟩ := mem_natSet.mp h
    exact False.elim (natCode_ne_one n hEq.symm)
  · intro h
    have h0 : natCode.{u} 0 ∈ᶻ one.{u} := by rw [← h]; exact mem_natSet.mpr ⟨0, rfl⟩
    rw [one, mem_singleton] at h0
    exact pair_ne_empty _ _ h0

theorem natSet_ne_rawPi.{u} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}) :
    natSet.{u} ≠ rawPi A B := by
  intro h
  have h0 : natCode.{u} 0 ∈ᶻ rawPi A B := by rw [← h]; exact mem_natSet.mpr ⟨0, rfl⟩
  rw [mem_rawPi] at h0
  have hs : singleton empty.{u} ∈ᶻ natCode.{u} 0 := by
    rw [natCode, pair, mem_upair]; exact Or.inl rfl
  obtain ⟨a, _, _, _, hEq⟩ := h0.1 _ hs
  have h1 := upair_eq_singleton hEq.symm
  have : a ∈ᶻ empty.{u} := by rw [← h1.1, mem_singleton]
  exact not_mem_empty _ this

/-- Semantic `Nat.rec`: structural recursion on `natCode n`. -/
noncomputable def zNatRec.{u} (z s : ZFSet.{u}) : Nat → ZFSet.{u}
  | 0 => z
  | n + 1 => zApp (zApp s (natCode n)) (zNatRec z s n)

noncomputable def zNatRecVal.{u} (z s t : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if h : ∃ n : Nat, t = natCode n then zNatRec z s (Classical.choose h) else empty

theorem zNatRecVal_code.{u} (z s : ZFSet.{u}) (n : Nat) :
    zNatRecVal z s (natCode n) = zNatRec z s n := by
  unfold zNatRecVal
  have hex : ∃ m : Nat, natCode.{u} n = natCode.{u} m := ⟨n, rfl⟩
  rw [dite_eq_left hex]
  have heq : n = Classical.choose hex := natCode_inj (Classical.choose_spec hex)
  rw [← heq]

/-! ### Quotients (`SemRel`, `EqvGenR`, `qClass`, `rawQuot`, `zQuot`, `zQuotMk`, `zQuotLift`)

Using `SemRel R a b := ∃ f, pair a f ∈ᶻ R ∧ pair b trueSet ∈ᶻ f` makes `EqvGenR`, `qClass`,
`rawQuot`, and `zQuot` commute with `ZFSet.lift` **unconditionally** (for every `A, R`),
while agreeing identically with `zApp (zApp R a) b = trueSet` on well-typed relations!
-/

/-- Purely membership-based relation decoding (commutes unconditionally with `ZFSet.lift`). -/
def SemRel.{u} (R a b : ZFSet.{u}) : Prop :=
  ∃ f : ZFSet.{u}, pair a f ∈ᶻ R ∧ pair b trueSet ∈ᶻ f

theorem semRel_lift.{u} {R a b : ZFSet.{u}} :
    SemRel (ZFSet.lift R) (ZFSet.lift a) (ZFSet.lift b) ↔ SemRel R a b := by
  constructor
  · rintro ⟨f', hf', hbf'⟩
    obtain ⟨w, hw, hwEq⟩ := mem_lift_iff.mp hf'
    have huMem : upair (ZFSet.lift a) f' ∈ᶻ ZFSet.lift w := by
      rw [← hwEq, pair, mem_upair]; exact Or.inr rfl
    obtain ⟨u, _, huEq⟩ := mem_lift_iff.mp huMem
    have hfMem : f' ∈ᶻ ZFSet.lift u := by
      rw [← huEq, mem_upair]; exact Or.inr rfl
    obtain ⟨f, _, rfl⟩ := mem_lift_iff.mp hfMem
    have hpw : pair a f = w := lift_inj (by rw [lift_pair, hwEq])
    have hbf : pair b trueSet ∈ᶻ f := by
      rw [← mem_lift, lift_pair, lift_trueSet]; exact hbf'
    exact ⟨f, hpw ▸ hw, hbf⟩
  · rintro ⟨f, hf, hbf⟩
    refine ⟨ZFSet.lift f, ?_, ?_⟩
    · rw [← lift_pair]; exact mem_lift.mpr hf
    · rw [← lift_trueSet, ← lift_pair]; exact mem_lift.mpr hbf

theorem zPi_eq_rawPi.{u} {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}}
    (h : ¬ ∀ a, a ∈ᶻ A → B a = trueSet) : zPi A B = rawPi A B := by
  unfold zPi; exact ite_eq_right h

/-- On well-typed binary relations `R ∈ zPi A (fun _ => zPi A (fun _ => propSet))`,
    `SemRel R a b` coincides identically with `zApp (zApp R a) b = trueSet`! -/
theorem semRel_iff_zApp.{u} {A R a b : ZFSet.{u}}
    (hR : R ∈ᶻ zPi A (fun _ => zPi A (fun _ => propSet))) (ha : a ∈ᶻ A) (hb : b ∈ᶻ A) :
    SemRel R a b ↔ zApp (zApp R a) b = trueSet := by
  have hInnerNe : zPi A (fun _ => propSet) ≠ trueSet := by
    intro h
    have := zPi_eq_trueSet_iff.mp h b hb
    have h1 : one.{u} ∈ᶻ propSet.{u} := by rw [this]; exact one_mem_trueSet
    exact one_not_mem_propSet h1
  have hOuterNe : ¬ ∀ x, x ∈ᶻ A → zPi A (fun _ => propSet) = trueSet :=
    fun h => hInnerNe (h a ha)
  have hRraw : R ∈ᶻ rawPi A (fun _ => zPi A (fun _ => propSet)) :=
    zPi_eq_rawPi hOuterNe ▸ hR
  have hRne : R ≠ one := fun h => one_not_mem_rawPi _ _ (h ▸ hRraw)
  rw [mem_rawPi] at hRraw
  obtain ⟨f, hf, hpf, huf⟩ := hRraw.2 a ha
  have hInner : ¬ ∀ x, x ∈ᶻ A → propSet.{u} = trueSet :=
    fun h => hInnerNe (zPi_eq_trueSet_iff.mpr h)
  have hfraw : f ∈ᶻ rawPi A (fun _ => propSet) :=
    zPi_eq_rawPi hInner ▸ hf
  have hfne : f ≠ one := fun h => one_not_mem_rawPi _ _ (h ▸ hfraw)
  have hApp1 : zApp R a = f := by
    unfold zApp; rw [ite_eq_right hRne]; exact rawApp_eq_of_unique hpf huf
  rw [mem_rawPi] at hfraw
  obtain ⟨p, _, hpp, hup⟩ := hfraw.2 b hb
  have hApp2 : zApp f b = p := by
    unfold zApp; rw [ite_eq_right hfne]; exact rawApp_eq_of_unique hpp hup
  rw [hApp1, hApp2]
  constructor
  · rintro ⟨f', hpf', hbf'⟩
    have hfEq : f' = f := huf f' hpf'
    subst hfEq
    exact (hup trueSet hbf').symm
  · intro hp
    subst hp
    exact ⟨f, hpf, hpp⟩

/-- Reflexive-symmetric-transitive closure of `SemRel R` on `A`. -/
inductive EqvGenR.{u} (A R : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} → Prop where
  | rel {a b} : a ∈ᶻ A → b ∈ᶻ A → SemRel R a b → EqvGenR A R a b
  | refl {a} : a ∈ᶻ A → EqvGenR A R a a
  | symm {a b} : EqvGenR A R a b → EqvGenR A R b a
  | trans {a b c} : EqvGenR A R a b → EqvGenR A R b c → EqvGenR A R a c

theorem EqvGenR.mems.{u} {A R x y : ZFSet.{u}} (h : EqvGenR A R x y) :
    x ∈ᶻ A ∧ y ∈ᶻ A := by
  induction h with
  | rel hx hy _ => exact ⟨hx, hy⟩
  | refl hx => exact ⟨hx, hx⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

theorem eqvGenR_lift.{u} {A R a b : ZFSet.{u}} :
    EqvGenR (ZFSet.lift A) (ZFSet.lift R) (ZFSet.lift a) (ZFSet.lift b) ↔ EqvGenR A R a b := by
  constructor
  · intro h
    suffices ∀ x y, EqvGenR (ZFSet.lift A) (ZFSet.lift R) x y →
        ∀ a₀ b₀, x = ZFSet.lift a₀ → y = ZFSet.lift b₀ → EqvGenR A R a₀ b₀ from
      this _ _ h a b rfl rfl
    intro x y hxy
    induction hxy with
    | rel hx hy hr =>
        rintro a₀ b₀ rfl rfl
        exact .rel (mem_lift.mp hx) (mem_lift.mp hy) (semRel_lift.mp hr)
    | refl hx =>
        rintro a₀ b₀ rfl heq
        have hab := lift_inj heq
        subst hab
        exact .refl (mem_lift.mp hx)
    | symm _ ih =>
        rintro a₀ b₀ rfl rfl
        exact .symm (ih b₀ a₀ rfl rfl)
    | trans h1 _ ih1 ih2 =>
        rintro a₀ b₀ rfl rfl
        obtain ⟨m₀, _, hmEq⟩ := mem_lift_iff.mp h1.mems.2
        exact .trans (ih1 a₀ m₀ rfl hmEq) (ih2 m₀ b₀ hmEq rfl)
  · intro h
    induction h with
    | rel ha hb hr => exact .rel (mem_lift.mpr ha) (mem_lift.mpr hb) (semRel_lift.mpr hr)
    | refl ha => exact .refl (mem_lift.mpr ha)
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Tagged equivalence class `[a]_R = pair propSet { x ∈ᶻ A | EqvGenR A R a x }`. -/
noncomputable def qClass.{u} (A R a : ZFSet.{u}) : ZFSet.{u} :=
  pair propSet (sep A (EqvGenR A R a))

theorem lift_qClass.{u} (A R a : ZFSet.{u}) :
    ZFSet.lift (qClass A R a) = qClass (ZFSet.lift A) (ZFSet.lift R) (ZFSet.lift a) := by
  unfold qClass
  rw [lift_pair, lift_propSet]
  congr 1
  exact lift_sep A (EqvGenR A R a) (EqvGenR (ZFSet.lift A) (ZFSet.lift R) (ZFSet.lift a))
    (fun _ _ => eqvGenR_lift)

theorem qClass_eq_iff.{u} {A R a b : ZFSet.{u}} (_ha : a ∈ᶻ A) (hb : b ∈ᶻ A) :
    qClass A R a = qClass A R b ↔ EqvGenR A R a b := by
  constructor
  · intro h
    have hSep := (pair_inj h).2
    have hmem : b ∈ᶻ sep A (EqvGenR A R b) := mem_sep.mpr ⟨hb, .refl hb⟩
    rw [← hSep, mem_sep] at hmem
    exact hmem.2
  · intro h
    unfold qClass
    congr 1
    apply ZFSet.ext; intro z
    rw [mem_sep, mem_sep]
    exact ⟨fun ⟨hz, h1⟩ => ⟨hz, .trans (.symm h) h1⟩,
           fun ⟨hz, h2⟩ => ⟨hz, .trans h h2⟩⟩

/-- Raw quotient set `{ qClass A R a | a ∈ᶻ A }` inside `ZFSet.{u}`. -/
noncomputable def rawQuot.{u} (A R : ZFSet.{u}) : ZFSet.{u} :=
  ofFamily (dom A) (fun x => qClass A R (domVal A x))

theorem mem_rawQuot.{u} {A R z : ZFSet.{u}} :
    z ∈ᶻ rawQuot A R ↔ ∃ a, a ∈ᶻ A ∧ z = qClass A R a := by
  rw [rawQuot, mem_ofFamily]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨domVal A x, mem_iff_exists_dom.mpr ⟨x, rfl⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, rfl⟩ := mem_iff_exists_dom.mp ha
    exact ⟨x, rfl⟩

theorem lift_rawQuot.{u} (A R : ZFSet.{u}) :
    ZFSet.lift (rawQuot A R) = rawQuot (ZFSet.lift A) (ZFSet.lift R) := by
  apply ZFSet.ext; intro z
  rw [mem_lift_iff, mem_rawQuot]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_rawQuot.mp hw
    exact ⟨ZFSet.lift a, mem_lift.mpr ha, lift_qClass A R a⟩
  · rintro ⟨a', ha', rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_lift_iff.mp ha'
    exact ⟨qClass A R a, mem_rawQuot.mpr ⟨a, ha, rfl⟩, (lift_qClass A R a).symm⟩

theorem isSemType_rawQuot.{u} (A R : ZFSet.{u}) : IsSemType (rawQuot A R) := by
  constructor
  · intro h
    obtain ⟨a, _, hEq⟩ := mem_rawQuot.mp h
    exact False.elim (pair_ne_one _ _ hEq.symm)
  · intro h
    have he : empty.{u} ∈ᶻ rawQuot A R := by rw [h]; exact empty_mem_one
    obtain ⟨a, _, hEq⟩ := mem_rawQuot.mp he
    exact pair_ne_empty _ _ hEq.symm

theorem rawQuot_ne_rawPi.{u} {A R A' : ZFSet.{u}} {B' : ZFSet.{u} → ZFSet.{u}} {fn : ZFSet.{u}}
    (hfn : fn ∈ᶻ rawQuot A R) : rawQuot A R ≠ rawPi A' B' := by
  intro h
  obtain ⟨a, _, rfl⟩ := mem_rawQuot.mp hfn
  have hIn : qClass A R a ∈ᶻ rawPi A' B' := h ▸ hfn
  rw [mem_rawPi] at hIn
  have hs : singleton propSet.{u} ∈ᶻ qClass A R a := by
    rw [qClass, pair, mem_upair]; exact Or.inl rfl
  obtain ⟨x, _, _, _, hEq⟩ := hIn.1 _ hs
  have h1 := upair_eq_singleton hEq.symm
  exact propSet_ne_singleton x h1.1.symm

/-- Semantic `Quot A R`: preserves `propSet` (`falseSet`/`trueSet`) for `Quot.{0}` and
    uses `rawQuot A R` otherwise, commuting unconditionally with `ZFSet.lift`! -/
noncomputable def zQuot.{u} (A R : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if A = falseSet then falseSet
  else if A = trueSet then trueSet
  else rawQuot A R

/-- Semantic `Quot.mk A R a`. -/
noncomputable def zQuotMk.{u} (A R a : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if A = trueSet then one
  else qClass A R a

/-- Semantic `Quot.lift A R f q`. -/
noncomputable def zQuotLift.{u} (A R f q : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if A = trueSet then zApp f one
  else if h : ∃ a, a ∈ᶻ A ∧ q = qClass A R a then zApp f (Classical.choose h)
  else empty

theorem lift_zQuot.{u} (A R : ZFSet.{u}) :
    ZFSet.lift (zQuot A R) = zQuot (ZFSet.lift A) (ZFSet.lift R) := by
  unfold zQuot
  by_cases hf : A = falseSet
  · subst hf
    rw [ite_eq_left rfl, lift_empty, ite_eq_left rfl]
  · have hf' : ZFSet.lift A ≠ falseSet.{u + 1} := fun h => hf (lift_inj (h.trans lift_empty.symm))
    rw [ite_eq_right hf, ite_eq_right hf']
    by_cases ht : A = trueSet
    · subst ht
      rw [ite_eq_left rfl, lift_trueSet, ite_eq_left rfl]
    · have ht' : ZFSet.lift A ≠ trueSet.{u + 1} := fun h => ht (lift_inj (h.trans lift_trueSet.symm))
      rw [ite_eq_right ht, ite_eq_right ht']
      exact lift_rawQuot A R

theorem isSemType_zQuot.{u} (A R : ZFSet.{u}) : IsSemType (zQuot A R) := by
  unfold zQuot
  split
  · exact isSemType_falseSet
  · split
    · exact isSemType_trueSet
    · exact isSemType_rawQuot A R

theorem zQuotMk_mem.{u} {A R a : ZFSet.{u}} (ha : a ∈ᶻ A) :
    zQuotMk A R a ∈ᶻ zQuot A R := by
  unfold zQuot zQuotMk
  by_cases hf : A = falseSet
  · subst hf; exact False.elim (not_mem_empty _ ha)
  · rw [ite_eq_right hf]
    by_cases ht : A = trueSet
    · rw [ite_eq_left ht, ite_eq_left ht]; exact one_mem_trueSet
    · rw [ite_eq_right ht, ite_eq_right ht]; exact mem_rawQuot.mpr ⟨a, ha, rfl⟩

theorem zQuot_exists_rep.{u} {A R q : ZFSet.{u}} (hq : q ∈ᶻ zQuot A R) :
    ∃ a, a ∈ᶻ A ∧ q = zQuotMk A R a := by
  unfold zQuot at hq
  by_cases hf : A = falseSet
  · rw [ite_eq_left hf] at hq; exact False.elim (not_mem_empty _ hq)
  · rw [ite_eq_right hf] at hq
    by_cases ht : A = trueSet
    · rw [ite_eq_left ht, trueSet, mem_singleton] at hq
      subst hq
      refine ⟨one, ht ▸ one_mem_trueSet, ?_⟩
      unfold zQuotMk; rw [ite_eq_left ht]
    · rw [ite_eq_right ht, mem_rawQuot] at hq
      obtain ⟨a, ha, rfl⟩ := hq
      refine ⟨a, ha, ?_⟩
      unfold zQuotMk; rw [ite_eq_right ht]

theorem zQuotMk_sound.{u} {A R a b : ZFSet.{u}}
    (ha : a ∈ᶻ A) (hb : b ∈ᶻ A) (hr : SemRel R a b) :
    zQuotMk A R a = zQuotMk A R b := by
  unfold zQuotMk
  by_cases ht : A = trueSet
  · rw [ite_eq_left ht, ite_eq_left ht]
  · rw [ite_eq_right ht, ite_eq_right ht]
    exact (qClass_eq_iff ha hb).mpr (.rel ha hb hr)

theorem zQuotLift_mem.{u} {A R B f q : ZFSet.{u}}
    (hf : f ∈ᶻ zPi A (fun _ => B)) (hq : q ∈ᶻ zQuot A R) :
    zQuotLift A R f q ∈ᶻ B := by
  unfold zQuotLift
  by_cases ht : A = trueSet
  · rw [ite_eq_left ht]
    exact zApp_mem hf (ht ▸ one_mem_trueSet)
  · rw [ite_eq_right ht]
    unfold zQuot at hq
    by_cases hfl : A = falseSet
    · rw [ite_eq_left hfl] at hq; exact False.elim (not_mem_empty _ hq)
    · rw [ite_eq_right hfl, ite_eq_right ht, mem_rawQuot] at hq
      rw [dite_eq_left hq]
      exact zApp_mem hf (Classical.choose_spec hq).1

theorem zQuotLift_mk.{u} {A R f a : ZFSet.{u}}
    (ha : a ∈ᶻ A)
    (hRespect : ∀ x y, x ∈ᶻ A → y ∈ᶻ A → SemRel R x y → zApp f x = zApp f y) :
    zQuotLift A R f (zQuotMk A R a) = zApp f a := by
  unfold zQuotLift zQuotMk
  by_cases ht : A = trueSet
  · rw [ite_eq_left ht]
    have ha1 : a = one := by rw [ht, trueSet, mem_singleton] at ha; exact ha
    rw [ha1]
  · rw [ite_eq_right ht, ite_eq_right ht]
    have hex : ∃ x, x ∈ᶻ A ∧ qClass A R a = qClass A R x := ⟨a, ha, rfl⟩
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    have hEqv : EqvGenR A R a (Classical.choose hex) :=
      (qClass_eq_iff ha hspec.1).mp hspec.2
    have hCongr : ∀ {x y}, EqvGenR A R x y → zApp f x = zApp f y := by
      intro x y h
      induction h with
      | rel hx hy hr => exact hRespect _ _ hx hy hr
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hCongr hEqv).symm

/-- Semantic `Classical.choice`: picks an arbitrary element of an inhabited set `A`. -/
noncomputable def zChoice.{u} (A : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if h : ∃ x, x ∈ᶻ A then Classical.choose h else empty

theorem zChoice_mem.{u} {A : ZFSet.{u}} (h : ∃ x, x ∈ᶻ A) : zChoice A ∈ᶻ A := by
  unfold zChoice
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Semantic `Iff a b` on propositions. -/
noncomputable def zIffVal.{u} (a b : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if a = b then trueSet else falseSet

/-- Semantic `Eq α a b`. -/
noncomputable def zEqVal.{u} (a b : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if a = b then trueSet else falseSet

/-- Semantic `Nonempty α`. -/
noncomputable def zNonemptyVal.{u} (A : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if ∃ x, x ∈ᶻ A then trueSet else falseSet

end SetOps

/-! ## Part 3: Inductive Finite Grothendieck Universe Tower (`FinUnivTower.{u} k`) -/

open SetOps

/-- Semantic types in a `k`-level universe tower `U : Fin (k + 1) → ZFSet.{u}`. -/
inductive GoodSet.{u} {k : Nat} (U : Fin (k + 1) → ZFSet.{u}) : ZFSet.{u} → Prop where
  | falseSet : GoodSet U falseSet
  | trueSet : GoodSet U trueSet
  | propSet : GoodSet U propSet
  | natSet : GoodSet U natSet
  | zQuot (A R : ZFSet.{u}) : GoodSet U (zQuot A R)
  | univ (i : Fin (k + 1)) : GoodSet U (U i)
  | zPi {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} :
      (∀ a, a ∈ᶻ A → GoodSet U (B a)) → GoodSet U (zPi A B)

/-- A `k`-level Grothendieck universe tower inside `ZFSet.{u} : Type (u + 1)`.
    Provides `U 0, U 1, ..., U k` with `U 0 = propSet`, `U i ∈ U (i + 1)`, cumulativity,
    `Nat ∈ U 1` (for `k ≥ 1`), and closure under `zPi` and `zQuot`! -/
structure FinUnivTower.{u} (k : Nat) where
  U : Fin (k + 1) → ZFSet.{u}
  u_zero : U ⟨0, Nat.zero_lt_succ k⟩ = propSet
  u_mem_succ : ∀ i : Fin k, U i.castSucc ∈ᶻ U i.succ
  u_subset : ∀ {i j : Fin (k + 1)}, i.val ≤ j.val → ∀ X, X ∈ᶻ U i → X ∈ᶻ U j
  u_elem_good : ∀ (i : Fin (k + 1)) (X : ZFSet.{u}), X ∈ᶻ U i → GoodSet U X
  falseSet_mem : ∀ i : Fin (k + 1), falseSet ∈ᶻ U i
  trueSet_mem : ∀ i : Fin (k + 1), trueSet ∈ᶻ U i
  one_not_mem : ∀ i : Fin (k + 1), ¬ (one ∈ᶻ U i)
  nat_mem : ∀ (h : 1 ≤ k), natSet ∈ᶻ U ⟨1, by omega⟩
  zPi_closed : ∀ (i : Fin (k + 1)), i.val ≠ 0 →
      ∀ A B, A ∈ᶻ U i → (∀ a, a ∈ᶻ A → B a ∈ᶻ U i) → zPi A B ∈ᶻ U i
  zQuot_closed : ∀ (i : Fin (k + 1)) (A R : ZFSet.{u}),
      A ∈ᶻ U i → R ∈ᶻ zPi A (fun _ => zPi A (fun _ => propSet)) → zQuot A R ∈ᶻ U i

namespace FinUnivTower

theorem isSemType_U.{u} {k : Nat} (T : FinUnivTower.{u} k) (i : Fin (k + 1)) :
    IsSemType (T.U i) := by
  refine ⟨fun h => False.elim (T.one_not_mem i h), fun h => ?_⟩
  have ht : trueSet.{u} ∈ᶻ one.{u} := h ▸ T.trueSet_mem i
  rw [one, mem_singleton] at ht
  exact falseSet_ne_trueSet ht.symm

theorem goodSet_isSemType.{u} {k : Nat} (T : FinUnivTower.{u} k) {X : ZFSet.{u}}
    (h : GoodSet T.U X) : IsSemType X := by
  cases h with
  | falseSet => exact isSemType_falseSet
  | trueSet => exact isSemType_trueSet
  | propSet => exact isSemType_propSet
  | natSet => exact isSemType_natSet
  | zQuot A R => exact isSemType_zQuot A R
  | univ i => exact T.isSemType_U i
  | zPi _ => exact isSemType_zPi _ _

/-- Key fiber extraction lemma for `GoodSet T.U`: if `GoodSet T.U (zPi A B)` and `fn ∈ᶻ zPi A B`,
    then every fiber `B a` (for `a ∈ᶻ A`) is itself `GoodSet T.U`! -/
theorem goodSet_zPi_fiber.{u} {k : Nat} (T : FinUnivTower.{u} k)
    {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} {fn a : ZFSet.{u}}
    (hGood : GoodSet T.U (zPi A B)) (hfn : fn ∈ᶻ zPi A B) (ha : a ∈ᶻ A) :
    GoodSet T.U (B a) := by
  generalize hX : zPi A B = X at hGood hfn
  cases hGood with
  | falseSet => exact False.elim (not_mem_empty _ hfn)
  | trueSet =>
      rw [zPi_eq_trueSet_iff.mp hX a ha]; exact .trueSet
  | propSet =>
      by_cases hAll : ∀ x, x ∈ᶻ A → B x = trueSet
      · rw [hAll a ha]; exact .trueSet
      · unfold zPi at hX; rw [ite_eq_right hAll] at hX
        have hEmp : empty.{u} ∈ᶻ rawPi A B := by rw [hX, propSet, mem_upair]; exact Or.inl rfl
        rw [mem_rawPi] at hEmp
        obtain ⟨_, _, hp, _⟩ := hEmp.2 a ha
        exact False.elim (not_mem_empty _ hp)
  | natSet =>
      by_cases hAll : ∀ x, x ∈ᶻ A → B x = trueSet
      · rw [hAll a ha]; exact .trueSet
      · unfold zPi at hX; rw [ite_eq_right hAll] at hX
        exact False.elim (natSet_ne_rawPi A B hX.symm)
  | zQuot A₀ R₀ =>
      by_cases hAll : ∀ x, x ∈ᶻ A → B x = trueSet
      · rw [hAll a ha]; exact .trueSet
      · unfold zPi at hX; rw [ite_eq_right hAll] at hX
        unfold zQuot at hX hfn
        by_cases hfl : A₀ = falseSet
        · rw [ite_eq_left hfl] at hfn; exact False.elim (not_mem_empty _ hfn)
        · rw [ite_eq_right hfl] at hX hfn
          by_cases ht : A₀ = trueSet
          · rw [ite_eq_left ht] at hX
            exact False.elim (rawPi_ne_trueSet A B hX)
          · rw [ite_eq_right ht] at hX hfn
            exact False.elim (rawQuot_ne_rawPi hfn hX.symm)
  | univ i =>
      by_cases hAll : ∀ x, x ∈ᶻ A → B x = trueSet
      · rw [hAll a ha]; exact .trueSet
      · unfold zPi at hX; rw [ite_eq_right hAll] at hX
        have hEmp : empty.{u} ∈ᶻ rawPi A B := hX ▸ T.falseSet_mem i
        rw [mem_rawPi] at hEmp
        obtain ⟨_, _, hp, _⟩ := hEmp.2 a ha
        exact False.elim (not_mem_empty _ hp)
  | @zPi A' B' hB' =>
      by_cases hAll : ∀ x, x ∈ᶻ A → B x = trueSet
      · rw [hAll a ha]; exact .trueSet
      · have hNe : zPi A B ≠ trueSet := fun h => hAll (zPi_eq_trueSet_iff.mp h)
        have ⟨hA, hB⟩ := zPi_eq_inv hX hNe (hX ▸ hfn)
        rw [hB a ha]
        exact hB' a (hA ▸ ha)

/-- Base tower `FinUnivTower.{0} 0` (just `U 0 = propSet` inside `ZFSet.{0} : Type 1`). -/
noncomputable def base : FinUnivTower.{0} 0 where
  U := fun _ => propSet
  u_zero := rfl
  u_mem_succ := fun i => i.elim0
  u_subset := fun _ _ h => h
  u_elem_good := fun _ X hX => by
    rw [propSet, mem_upair] at hX
    rcases hX with rfl | rfl
    · exact .falseSet
    · exact .trueSet
  falseSet_mem := fun _ => by rw [propSet, mem_upair]; exact Or.inl rfl
  trueSet_mem := fun _ => by rw [propSet, mem_upair]; exact Or.inr rfl
  one_not_mem := fun _ => one_not_mem_propSet
  nat_mem := fun h => by omega
  zPi_closed := fun i hne => by omega
  zQuot_closed := fun _ A R hA _ => by
    rw [propSet, mem_upair] at hA
    rcases hA with rfl | rfl
    · unfold zQuot; rw [ite_eq_left rfl, propSet, mem_upair]; exact Or.inl rfl
    · unfold zQuot; rw [ite_eq_right falseSet_ne_trueSet.symm, ite_eq_left rfl, propSet, mem_upair]
      exact Or.inr rfl

/-- Helper: extend `U : Fin (k + 1) → ZFSet.{u}` by lifting old levels and adding a new top
    Grothendieck universe `U_{k+1} = { lift X | GoodSet U X }` inside `ZFSet.{u + 1}`. -/
noncomputable def succU.{u} {k : Nat} (U : Fin (k + 1) → ZFSet.{u}) :
    Fin (k + 2) → ZFSet.{u + 1} :=
  fun i =>
    if h : i.val < k + 1 then
      ZFSet.lift (U ⟨i.val, h⟩)
    else
      ofFamily { X : ZFSet.{u} // GoodSet U X } (fun x => ZFSet.lift x.val)

private theorem succU_castSucc.{u} {k : Nat} (U : Fin (k + 1) → ZFSet.{u}) (i : Fin (k + 1)) :
    succU U i.castSucc = ZFSet.lift (U i) := by
  unfold succU
  have hlt : i.castSucc.val < k + 1 := i.isLt
  rw [dite_eq_left hlt]; rfl

private theorem succU_last.{u} {k : Nat} (U : Fin (k + 1) → ZFSet.{u}) :
    succU U ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ =
      ofFamily { X : ZFSet.{u} // GoodSet U X } (fun x => ZFSet.lift x.val) := by
  unfold succU
  have hnot : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
  rw [dite_eq_right hnot]

private theorem mem_succU_last.{u} {k : Nat} (U : Fin (k + 1) → ZFSet.{u}) {Y : ZFSet.{u + 1}} :
    Y ∈ᶻ succU U ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ↔
      ∃ X : ZFSet.{u}, GoodSet U X ∧ Y = ZFSet.lift X := by
  rw [succU_last, mem_ofFamily]
  constructor
  · rintro ⟨⟨X, hX⟩, rfl⟩; exact ⟨X, hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩; exact ⟨⟨X, hX⟩, rfl⟩

private theorem goodSet_lift.{u} {k : Nat} (U : Fin (k + 1) → ZFSet.{u}) {X : ZFSet.{u}}
    (h : GoodSet U X) : GoodSet (succU U) (ZFSet.lift X) := by
  open Classical in
  induction h with
  | falseSet => rw [lift_empty]; exact .falseSet
  | trueSet => rw [lift_trueSet]; exact .trueSet
  | propSet => rw [lift_propSet]; exact .propSet
  | natSet => rw [lift_natSet]; exact .natSet
  | zQuot A R => rw [lift_zQuot]; exact .zQuot _ _
  | univ i => rw [← succU_castSucc]; exact .univ i.castSucc
  | @zPi A B _ ih =>
      rw [lift_zPi A B (fun x => if h : ∃ a₀, a₀ ∈ᶻ A ∧ x = ZFSet.lift a₀ then ZFSet.lift (B (Classical.choose h)) else empty.{u + 1})]
      · apply GoodSet.zPi
        intro x hx
        obtain ⟨a₀, ha₀, rfl⟩ := mem_lift_iff.mp hx
        have hex : ∃ a₁, a₁ ∈ᶻ A ∧ ZFSet.lift a₀ = ZFSet.lift a₁ := ⟨a₀, ha₀, rfl⟩
        rw [dite_eq_left hex]
        have heq := lift_inj (Classical.choose_spec hex).2
        rw [← heq]
        exact ih a₀ ha₀
      · intro a₀ ha₀
        have hex : ∃ a₁, a₁ ∈ᶻ A ∧ ZFSet.lift a₀ = ZFSet.lift a₁ := ⟨a₀, ha₀, rfl⟩
        rw [dite_eq_left hex]
        have heq := lift_inj (Classical.choose_spec hex).2
        rw [← heq]

/-- **Grothendieck universe tower step:** lifts any `FinUnivTower.{u} k` (in `Type (u + 1)`)
    into `FinUnivTower.{u + 1} (k + 1)` (in `Type (u + 2)`), adding one more Grothendieck
    universe on top! Notice the mandatory `+ 1` universe bump — Lean's manifestation of
    Gödel's Second Incompleteness Theorem. -/
noncomputable def succ.{u} {k : Nat} (T : FinUnivTower.{u} k) : FinUnivTower.{u + 1} (k + 1) where
  U := succU T.U
  u_zero := by
    have h := succU_castSucc T.U ⟨0, Nat.zero_lt_succ k⟩
    change succU T.U (Fin.castSucc ⟨0, Nat.zero_lt_succ k⟩) = propSet
    rw [h, T.u_zero, lift_propSet]
  u_mem_succ := fun i => by
    by_cases hi : i.val < k
    · have hlt1 : i.castSucc.val < k + 1 := by simp [Fin.val_castSucc]
      have hlt2 : i.succ.val < k + 1 := by simp [Fin.val_succ]; omega
      have h1 : succU T.U i.castSucc = ZFSet.lift (T.U (Fin.castSucc ⟨i.val, hi⟩)) := by
        unfold succU; rw [dite_eq_left hlt1]; rfl
      have h2 : succU T.U i.succ = ZFSet.lift (T.U (Fin.succ ⟨i.val, hi⟩)) := by
        unfold succU; rw [dite_eq_left hlt2]; rfl
      rw [h1, h2, mem_lift]
      exact T.u_mem_succ ⟨i.val, hi⟩
    · have hik : i.val = k := by omega
      have hlt1 : i.castSucc.val < k + 1 := by simp [Fin.val_castSucc]
      have h1 : succU T.U i.castSucc = ZFSet.lift (T.U ⟨k, Nat.lt_succ_self k⟩) := by
        unfold succU; rw [dite_eq_left hlt1]
        congr 1; exact congrArg T.U (Fin.ext (by simp [Fin.val_castSucc, hik]))
      have h2 : i.succ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp [Fin.val_succ, hik])
      rw [h1, h2, mem_succU_last]
      exact ⟨T.U ⟨k, Nat.lt_succ_self k⟩, .univ _, rfl⟩
  u_subset := fun {i j} hij X hX => by
    by_cases hj : j.val < k + 1
    · have hi : i.val < k + 1 := Nat.lt_of_le_of_lt hij hj
      unfold succU at hX ⊢
      rw [dite_eq_left hi] at hX
      rw [dite_eq_left hj]
      obtain ⟨X₀, hX₀, rfl⟩ := mem_lift_iff.mp hX
      exact mem_lift.mpr (T.u_subset hij X₀ hX₀)
    · have hjk : j = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp; omega)
      subst hjk
      by_cases hi : i.val < k + 1
      · unfold succU at hX
        rw [dite_eq_left hi] at hX
        obtain ⟨X₀, hX₀, rfl⟩ := mem_lift_iff.mp hX
        rw [mem_succU_last]
        exact ⟨X₀, T.u_elem_good ⟨i.val, hi⟩ X₀ hX₀, rfl⟩
      · have hik : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp; omega)
        subst hik; exact hX
  u_elem_good := fun i X hX => by
    by_cases hi : i.val < k + 1
    · unfold succU at hX
      rw [dite_eq_left hi] at hX
      obtain ⟨X₀, hX₀, rfl⟩ := mem_lift_iff.mp hX
      exact goodSet_lift T.U (T.u_elem_good ⟨i.val, hi⟩ X₀ hX₀)
    · have hik : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp; omega)
      subst hik
      obtain ⟨X₀, hX₀, rfl⟩ := (mem_succU_last T.U).mp hX
      exact goodSet_lift T.U hX₀
  falseSet_mem := fun i => by
    by_cases hi : i.val < k + 1
    · unfold succU; rw [dite_eq_left hi]
      change empty.{u + 1} ∈ᶻ _
      rw [← lift_empty, mem_lift]
      exact T.falseSet_mem ⟨i.val, hi⟩
    · have hik : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp; omega)
      subst hik; rw [mem_succU_last]
      exact ⟨falseSet.{u}, .falseSet, lift_empty.symm⟩
  trueSet_mem := fun i => by
    by_cases hi : i.val < k + 1
    · unfold succU; rw [dite_eq_left hi, ← lift_trueSet, mem_lift]
      exact T.trueSet_mem ⟨i.val, hi⟩
    · have hik : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp; omega)
      subst hik; rw [mem_succU_last]
      exact ⟨trueSet.{u}, .trueSet, lift_trueSet.symm⟩
  one_not_mem := fun i h => by
    by_cases hi : i.val < k + 1
    · unfold succU at h; rw [dite_eq_left hi, ← lift_one, mem_lift] at h
      exact T.one_not_mem ⟨i.val, hi⟩ h
    · have hik : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp; omega)
      subst hik; rw [mem_succU_last] at h
      obtain ⟨X₀, hG, hEq⟩ := h
      exact (T.goodSet_isSemType hG).2 (lift_inj (hEq.symm.trans lift_one.symm))
  nat_mem := fun _ => by
    by_cases hk : 1 < k + 1
    · unfold succU; rw [dite_eq_left hk, ← lift_natSet, mem_lift]
      exact T.nat_mem (by omega)
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [mem_succU_last]
      exact ⟨natSet.{u}, .natSet, lift_natSet.symm⟩
  zPi_closed := fun i hne A B hA hB => by
    open Classical in
    by_cases hi : i.val < k + 1
    · unfold succU at hA hB ⊢
      rw [dite_eq_left hi] at hA hB ⊢
      obtain ⟨A₀, hA₀, rfl⟩ := mem_lift_iff.mp hA
      have hEx : ∀ a₀ : ZFSet.{u}, ∃ B₀ : ZFSet.{u},
          a₀ ∈ᶻ A₀ → B₀ ∈ᶻ T.U ⟨i.val, hi⟩ ∧ B (ZFSet.lift a₀) = ZFSet.lift B₀ := by
        intro a₀
        by_cases ha : a₀ ∈ᶻ A₀
        · obtain ⟨B₀, hB₀, hEq⟩ := mem_lift_iff.mp (hB (ZFSet.lift a₀) (mem_lift.mpr ha))
          exact ⟨B₀, fun _ => ⟨hB₀, hEq⟩⟩
        · exact ⟨empty.{u}, fun h => False.elim (ha h)⟩
      let B₀ : ZFSet.{u} → ZFSet.{u} := fun a₀ => Classical.choose (hEx a₀)
      have hPi0 : zPi A₀ B₀ ∈ᶻ T.U ⟨i.val, hi⟩ :=
        T.zPi_closed ⟨i.val, hi⟩ hne A₀ B₀ hA₀ (fun a₀ ha₀ => (Classical.choose_spec (hEx a₀) ha₀).1)
      rw [← lift_zPi A₀ B₀ B (fun a₀ ha₀ => (Classical.choose_spec (hEx a₀) ha₀).2), mem_lift]
      exact hPi0
    · have hik : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp; omega)
      subst hik
      rw [mem_succU_last] at hA ⊢
      obtain ⟨A₀, _, rfl⟩ := hA
      have hEx : ∀ a₀ : ZFSet.{u}, ∃ B₀ : ZFSet.{u},
          a₀ ∈ᶻ A₀ → GoodSet T.U B₀ ∧ B (ZFSet.lift a₀) = ZFSet.lift B₀ := by
        intro a₀
        by_cases ha : a₀ ∈ᶻ A₀
        · obtain ⟨B₀, hB₀, hEq⟩ := (mem_succU_last T.U).mp (hB (ZFSet.lift a₀) (mem_lift.mpr ha))
          exact ⟨B₀, fun _ => ⟨hB₀, hEq⟩⟩
        · exact ⟨empty.{u}, fun h => False.elim (ha h)⟩
      let B₀ : ZFSet.{u} → ZFSet.{u} := fun a₀ => Classical.choose (hEx a₀)
      refine ⟨zPi A₀ B₀, .zPi (fun a₀ ha₀ => (Classical.choose_spec (hEx a₀) ha₀).1), ?_⟩
      exact (lift_zPi A₀ B₀ B (fun a₀ ha₀ => (Classical.choose_spec (hEx a₀) ha₀).2)).symm
  zQuot_closed := fun i A R hA hR => by
    have pullR : ∀ (A₀ : ZFSet.{u}),
        R ∈ᶻ zPi (ZFSet.lift A₀) (fun _ => zPi (ZFSet.lift A₀) (fun _ => propSet)) →
        ∃ R₀ : ZFSet.{u}, R₀ ∈ᶻ zPi A₀ (fun _ => zPi A₀ (fun _ => propSet)) ∧ R = ZFSet.lift R₀ := by
      intro A₀ hR'
      have hLiftInner :
          ZFSet.lift (zPi A₀ (fun _ => propSet)) = zPi (ZFSet.lift A₀) (fun _ => propSet) :=
        lift_zPi A₀ (fun _ => propSet) (fun _ => propSet) (fun _ _ => lift_propSet.symm)
      have hLiftOuter :
          ZFSet.lift (zPi A₀ (fun _ => zPi A₀ (fun _ => propSet))) =
            zPi (ZFSet.lift A₀) (fun _ => zPi (ZFSet.lift A₀) (fun _ => propSet)) :=
        lift_zPi A₀ (fun _ => zPi A₀ (fun _ => propSet))
          (fun _ => zPi (ZFSet.lift A₀) (fun _ => propSet))
          (fun _ _ => hLiftInner.symm)
      rw [← hLiftOuter] at hR'
      exact mem_lift_iff.mp hR'
    by_cases hi : i.val < k + 1
    · unfold succU at hA ⊢
      rw [dite_eq_left hi] at hA ⊢
      obtain ⟨A₀, hA₀, rfl⟩ := mem_lift_iff.mp hA
      obtain ⟨R₀, hR₀, rfl⟩ := pullR A₀ hR
      rw [← lift_zQuot, mem_lift]
      exact T.zQuot_closed ⟨i.val, hi⟩ A₀ R₀ hA₀ hR₀
    · have hik : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp; omega)
      subst hik
      rw [mem_succU_last] at hA ⊢
      obtain ⟨A₀, _, rfl⟩ := hA
      obtain ⟨R₀, _, rfl⟩ := pullR A₀ hR
      exact ⟨zQuot A₀ R₀, .zQuot A₀ R₀, (lift_zQuot A₀ R₀).symm⟩

/-- Concrete Grothendieck towers for `k = 1, 2, 3, 4` inside Lean's `Type 2, Type 3, Type 4, Type 5`. -/
noncomputable def tower1 : FinUnivTower.{1} 1 := base.succ
noncomputable def tower2 : FinUnivTower.{2} 2 := tower1.succ
noncomputable def tower3 : FinUnivTower.{3} 3 := tower2.succ
noncomputable def tower4 : FinUnivTower.{4} 4 := tower3.succ

/-- Safe lookup of universe `U n` (clamped at `k` for out-of-range `n`). -/
noncomputable def uAt.{u} {k : Nat} (T : FinUnivTower.{u} k) (n : Nat) : ZFSet.{u} :=
  if h : n ≤ k then T.U ⟨n, Nat.lt_succ_of_le h⟩ else T.U ⟨k, Nat.lt_succ_self k⟩

theorem uAt_eq.{u} {k : Nat} (T : FinUnivTower.{u} k) {n : Nat} (h : n ≤ k) :
    T.uAt n = T.U ⟨n, Nat.lt_succ_of_le h⟩ := by
  unfold uAt; rw [dite_eq_left h]

theorem uAt_zero.{u} {k : Nat} (T : FinUnivTower.{u} k) : T.uAt 0 = propSet := by
  rw [T.uAt_eq (Nat.zero_le k), T.u_zero]

theorem uAt_mem_succ.{u} {k : Nat} (T : FinUnivTower.{u} k) {n : Nat} (h : n < k) :
    T.uAt n ∈ᶻ T.uAt (n + 1) := by
  rw [T.uAt_eq (Nat.le_of_lt h), T.uAt_eq h]
  exact T.u_mem_succ ⟨n, h⟩

theorem uAt_good.{u} {k : Nat} (T : FinUnivTower.{u} k) (n : Nat) : GoodSet T.U (T.uAt n) := by
  unfold uAt; split <;> exact .univ _

theorem uAt_elem_good.{u} {k : Nat} (T : FinUnivTower.{u} k) (n : Nat) {X : ZFSet.{u}}
    (hX : X ∈ᶻ T.uAt n) : GoodSet T.U X := by
  unfold uAt at hX; split at hX <;> exact T.u_elem_good _ X hX

theorem uAt_subset.{u} {k : Nat} (T : FinUnivTower.{u} k) {m n : Nat} (hmn : m ≤ n) (hn : n ≤ k)
    {X : ZFSet.{u}} (hX : X ∈ᶻ T.uAt m) : X ∈ᶻ T.uAt n := by
  rw [T.uAt_eq (Nat.le_trans hmn hn)] at hX
  rw [T.uAt_eq hn]
  exact T.u_subset hmn X hX

theorem uAt_zPi_closed.{u} {k : Nat} (T : FinUnivTower.{u} k) {n : Nat} (hn : n ≤ k) (hpos : n ≠ 0)
    {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}}
    (hA : A ∈ᶻ T.uAt n) (hB : ∀ a, a ∈ᶻ A → B a ∈ᶻ T.uAt n) :
    zPi A B ∈ᶻ T.uAt n := by
  rw [T.uAt_eq hn] at hA hB ⊢
  exact T.zPi_closed ⟨n, Nat.lt_succ_of_le hn⟩ hpos A B hA hB

theorem uAt_zQuot_closed.{u} {k : Nat} (T : FinUnivTower.{u} k) {n : Nat} (hn : n ≤ k)
    {A R : ZFSet.{u}} (hA : A ∈ᶻ T.uAt n)
    (hR : R ∈ᶻ zPi A (fun _ => zPi A (fun _ => propSet))) :
    zQuot A R ∈ᶻ T.uAt n := by
  rw [T.uAt_eq hn] at hA ⊢
  exact T.zQuot_closed ⟨n, Nat.lt_succ_of_le hn⟩ A R hA hR

end FinUnivTower

/-! ## Part 4: Semantic Environment, Total Evaluation, and Full Soundness -/

namespace Soundness

open SetOps FinUnivTower

/-! ### Helper Properties of `FinUnivTower.uAt` -/

theorem uAt_mono.{u} {k : Nat} (T : FinUnivTower.{u} k) {m n : Nat} (hmn : m ≤ n)
    {X : ZFSet.{u}} (hX : X ∈ᶻ T.uAt m) : X ∈ᶻ T.uAt n := by
  unfold uAt at hX ⊢
  by_cases hm : m ≤ k
  · rw [dite_eq_left hm] at hX
    by_cases hn : n ≤ k
    · rw [dite_eq_left hn]; exact T.u_subset hmn X hX
    · rw [dite_eq_right hn]; exact T.u_subset hm X hX
  · have hn : ¬ (n ≤ k) := by omega
    rw [dite_eq_right hm] at hX
    rw [dite_eq_right hn]
    exact hX

theorem uAt_zPi_closed_any.{u} {k : Nat} (T : FinUnivTower.{u} k) (hk : 1 ≤ k) {n : Nat}
    (hpos : n ≠ 0) {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}}
    (hA : A ∈ᶻ T.uAt n) (hB : ∀ a, a ∈ᶻ A → B a ∈ᶻ T.uAt n) :
    zPi A B ∈ᶻ T.uAt n := by
  unfold uAt at hA hB ⊢
  by_cases hn : n ≤ k
  · rw [dite_eq_left hn] at hA hB ⊢
    exact T.zPi_closed ⟨n, Nat.lt_succ_of_le hn⟩ hpos A B hA hB
  · rw [dite_eq_right hn] at hA hB ⊢
    exact T.zPi_closed ⟨k, Nat.lt_succ_self k⟩ (by simp; omega) A B hA hB

theorem uAt_zQuot_closed_any.{u} {k : Nat} (T : FinUnivTower.{u} k) (n : Nat)
    {A R : ZFSet.{u}} (hA : A ∈ᶻ T.uAt n)
    (hR : R ∈ᶻ zPi A (fun _ => zPi A (fun _ => propSet))) :
    zQuot A R ∈ᶻ T.uAt n := by
  unfold uAt at hA ⊢
  by_cases hn : n ≤ k
  · rw [dite_eq_left hn] at hA ⊢
    exact T.zQuot_closed ⟨n, Nat.lt_succ_of_le hn⟩ A R hA hR
  · rw [dite_eq_right hn] at hA ⊢
    exact T.zQuot_closed ⟨k, Nat.lt_succ_self k⟩ A R hA hR

theorem uAt_nat_mem.{u} {k : Nat} (T : FinUnivTower.{u} k) (hk : 1 ≤ k) :
    natSet.{u} ∈ᶻ T.uAt 1 := by
  rw [T.uAt_eq hk]
  exact T.nat_mem hk

theorem uAt_propSet_mem_one.{u} {k : Nat} (T : FinUnivTower.{u} k) (hk : 1 ≤ k) :
    propSet.{u} ∈ᶻ T.uAt 1 := by
  rw [← T.uAt_zero]
  exact T.uAt_mem_succ (by omega)

/-! ### Semantic Interpretation of All 22 Prelude Constants -/

/-- Semantic environment mapping `(constName, levelArgs)` to a `ZFSet.{u}`. -/
abbrev SemEnv.{u} := String → List Nat → ZFSet.{u}

def SemEnv.insert.{u} (senv : SemEnv.{u}) (name : String) (f : List Nat → ZFSet.{u}) : SemEnv.{u} :=
  fun n ls => if n == name then f ls else senv n ls

/-- Semantic `Iff : Prop → Prop → Prop`. -/
noncomputable def zIffFn.{u} : ZFSet.{u} :=
  zLam propSet fun a => zLam propSet fun b => zIffVal a b

/-- Semantic `Iff.rec.{u}`. -/
noncomputable def zIffRecFn.{u} (Urec : ZFSet.{u}) : ZFSet.{u} :=
  zLam propSet fun a =>
    zLam propSet fun b =>
      zLam (zPi (zIffVal a b) fun _ => Urec) fun m =>
        zLam (zPi (zPi a fun _ => b) fun _ => zPi (zPi b fun _ => a) fun _ => zApp m one) fun minor =>
          zLam (zIffVal a b) fun _ =>
            zApp (zApp minor one) one

/-- Semantic `Eq.{u} : ∀ (α : Sort u), α → α → Prop`. -/
noncomputable def zEqFn.{u} (U : ZFSet.{u}) : ZFSet.{u} :=
  zLam U fun α => zLam α fun a => zLam α fun b => zEqVal a b

/-- Semantic `Eq.rec.{u_rec, u}`. -/
noncomputable def zEqRecFn.{u} (Urec U : ZFSet.{u}) : ZFSet.{u} :=
  zLam U fun α =>
    zLam α fun a =>
      zLam (zPi α fun b => zPi (zEqVal a b) fun _ => Urec) fun m =>
        zLam (zApp (zApp m a) one) fun minor =>
          zLam α fun b =>
            zLam (zEqVal a b) fun _ =>
              minor

/-- Semantic `Nonempty.{u} : Sort u → Prop`. -/
noncomputable def zNonemptyFn.{u} (U : ZFSet.{u}) : ZFSet.{u} :=
  zLam U fun α => zNonemptyVal α

/-- Semantic `Nat.succ : Nat → Nat`. -/
noncomputable def zNatSuccFn.{u} : ZFSet.{u} :=
  zLam natSet fun n => pair one n

/-- Semantic `Nat.rec.{u_rec}`. -/
noncomputable def zNatRecFn.{u} (Urec : ZFSet.{u}) : ZFSet.{u} :=
  zLam (zPi natSet fun _ => Urec) fun m =>
    zLam (zApp m (natCode 0)) fun z =>
      zLam (zPi natSet fun n => zPi (zApp m n) fun _ => zApp m (pair one n)) fun s =>
        zLam natSet fun t =>
          zNatRecVal z s t

/-- Semantic `Quot.{u} : ∀ (α : Sort u), (α → α → Prop) → Sort u`. -/
noncomputable def zQuotFn.{u} (U : ZFSet.{u}) : ZFSet.{u} :=
  zLam U fun α =>
    zLam (zPi α fun _ => zPi α fun _ => propSet) fun r =>
      zQuot α r

/-- Semantic `Quot.mk.{u} : ∀ (α : Sort u) (r : α → α → Prop), α → Quot.{u} α r`. -/
noncomputable def zQuotMkFn.{u} (U : ZFSet.{u}) : ZFSet.{u} :=
  zLam U fun α =>
    zLam (zPi α fun _ => zPi α fun _ => propSet) fun r =>
      zLam α fun a =>
        zQuotMk α r a

/-- Semantic `Quot.lift.{u, v}`. -/
noncomputable def zQuotLiftFn.{u} (Uu Uv : ZFSet.{u}) : ZFSet.{u} :=
  zLam Uu fun α =>
    zLam (zPi α fun _ => zPi α fun _ => propSet) fun r =>
      zLam Uv fun β =>
        zLam (zPi α fun _ => β) fun f =>
          zLam (zPi α fun a => zPi α fun b =>
            zPi (zApp (zApp r a) b) fun _ => zEqVal (zApp f a) (zApp f b)) fun _ =>
            zLam (zQuot α r) fun q =>
              zQuotLift α r f q

/-- Semantic `Classical.choice.{u} : ∀ (α : Sort u), Nonempty.{u} α → α`. -/
noncomputable def zChoiceFn.{u} (U : ZFSet.{u}) : ZFSet.{u} :=
  zLam U fun α =>
    zLam (zNonemptyVal α) fun _ =>
      zChoice α

/-- Semantic interpretation of all 22 constants in `Prelude.leanPreludeEnv`. -/
noncomputable def preludeSemEnv.{u} {k : Nat} (T : FinUnivTower.{u} k) : SemEnv.{u}
  | "False", _ => falseSet
  | "False.rec", _ => one
  | "Iff", _ => zIffFn
  | "Iff.intro", _ => one
  | "Iff.rec", [lu] => zIffRecFn (T.uAt lu)
  | "Eq", [lu] => zEqFn (T.uAt lu)
  | "Eq.refl", _ => one
  | "Eq.rec", [luRec, lu] => zEqRecFn (T.uAt luRec) (T.uAt lu)
  | "Nonempty", [lu] => zNonemptyFn (T.uAt lu)
  | "Nonempty.intro", _ => one
  | "Nonempty.rec", _ => one
  | "Nat", _ => natSet
  | "Nat.zero", _ => natCode 0
  | "Nat.succ", _ => zNatSuccFn
  | "Nat.rec", [luRec] => zNatRecFn (T.uAt luRec)
  | "Quot", [lu] => zQuotFn (T.uAt lu)
  | "Quot.mk", [lu] => zQuotMkFn (T.uAt lu)
  | "Quot.lift", [lu, lv] => zQuotLiftFn (T.uAt lu) (T.uAt lv)
  | "Quot.ind", _ => one
  | "propext", _ => one
  | "Quot.sound", _ => one
  | "Classical.choice", [lu] => zChoiceFn (T.uAt lu)
  | _, _ => empty

/-! ### Total Evaluation Function & Syntactic Substitution Lemmas -/

/-- Semantic value of `VExpr.expandStrLit s` inside `senv`. -/
noncomputable def evalStrLit.{u} (senv : SemEnv.{u}) (s : String) : ZFSet.{u} :=
  let charTy := senv "Char" []
  let nilChar := zApp (senv "List.nil" [0]) charTy
  let charList := s.toList.foldr (fun c acc =>
    zApp (zApp (zApp (senv "List.cons" [0]) charTy) (zApp (senv "Char.ofNat" []) (natCode c.toNat))) acc)
    nilChar
  zApp (senv "String.ofList" []) charList

/-- Total evaluation of any `VExpr` inside a `k`-level Grothendieck tower `T`. -/
noncomputable def eval.{u} {k : Nat} (T : FinUnivTower.{u} k) (senv : SemEnv.{u})
    (val : String → Nat) (ρ : List ZFSet.{u}) : VExpr → ZFSet.{u}
  | .bvar i => ρ.getD i empty
  | .sort u => T.uAt (u.eval val)
  | .const name ls => senv name (ls.map (VLevel.eval val))
  | .app f a => zApp (eval T senv val ρ f) (eval T senv val ρ a)
  | .lam A b => zLam (eval T senv val ρ A) (fun x => eval T senv val (x :: ρ) b)
  | .forallE A B => zPi (eval T senv val ρ A) (fun x => eval T senv val (x :: ρ) B)
  | .letE _ v b => eval T senv val (eval T senv val ρ v :: ρ) b
  | .proj _ _ _ => one
  | .lit (.natVal n) => natCode n
  | .lit (.strVal s) => evalStrLit senv s

theorem eval_expandStrLit.{u} {k : Nat} (T : FinUnivTower.{u} k) (senv : SemEnv.{u})
    (val : String → Nat) (ρ : List ZFSet.{u}) (s : String) :
    eval T senv val ρ (VExpr.expandStrLit s) = evalStrLit senv s := by
  unfold VExpr.expandStrLit evalStrLit
  simp only [eval, List.map_nil]
  congr 1
  generalize s.toList = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.foldr_cons]
      exact congrArg _ ih

private theorem getD_insert_lift.{u} (ρ₁ ρ₂ ins : List ZFSet.{u}) (i : Nat) :
    (ρ₁ ++ ins ++ ρ₂).getD (if i < ρ₁.length then i else i + ins.length) empty =
      (ρ₁ ++ ρ₂).getD i empty := by
  split
  · rename_i h
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rename_i h
    have hge : ρ₁.length ≤ i := Nat.le_of_not_lt h
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega : ρ₁.length ≤ i + ins.length)]
    rw [List.getElem?_append_right (by omega : ins.length ≤ i + ins.length - ρ₁.length)]
    rw [List.getElem?_append_right hge]
    congr 2; omega

theorem eval_liftN.{u} {k : Nat} (T : FinUnivTower.{u} k) (senv : SemEnv.{u})
    (val : String → Nat) (ρ₁ ins ρ₂ : List ZFSet.{u}) :
    ∀ (e : VExpr),
      eval T senv val (ρ₁ ++ ins ++ ρ₂) (e.liftN ins.length ρ₁.length) =
        eval T senv val (ρ₁ ++ ρ₂) e
  | .bvar i => by
      simp only [VExpr.liftN]
      split
      · rename_i h
        simp only [eval, List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.append_assoc]
      · rename_i h
        simpa [eval, h] using getD_insert_lift ρ₁ ρ₂ ins i
  | .sort _ => rfl
  | .const _ _ => rfl
  | .app f a => by
      simp only [VExpr.liftN, eval]
      rw [eval_liftN T senv val ρ₁ ins ρ₂ f, eval_liftN T senv val ρ₁ ins ρ₂ a]
  | .lam A b => by
      simp only [VExpr.liftN, eval]
      rw [eval_liftN T senv val ρ₁ ins ρ₂ A]
      exact zLam_congr rfl fun x _ => eval_liftN T senv val (x :: ρ₁) ins ρ₂ b
  | .forallE A B => by
      simp only [VExpr.liftN, eval]
      rw [eval_liftN T senv val ρ₁ ins ρ₂ A]
      exact zPi_congr rfl fun x _ => eval_liftN T senv val (x :: ρ₁) ins ρ₂ B
  | .letE _ v b => by
      simp only [VExpr.liftN, eval]
      rw [eval_liftN T senv val ρ₁ ins ρ₂ v]
      exact eval_liftN T senv val (eval T senv val (ρ₁ ++ ρ₂) v :: ρ₁) ins ρ₂ b
  | .proj _ _ _ => rfl
  | .lit (.natVal _) => rfl
  | .lit (.strVal _) => rfl

theorem eval_lift.{u} {k : Nat} (T : FinUnivTower.{u} k) (senv : SemEnv.{u})
    (val : String → Nat) (x : ZFSet.{u}) (ρ : List ZFSet.{u}) (e : VExpr) :
    eval T senv val (x :: ρ) e.lift = eval T senv val ρ e :=
  eval_liftN T senv val [] [x] ρ e

theorem eval_substAt.{u} {k : Nat} (T : FinUnivTower.{u} k) (senv : SemEnv.{u})
    (val : String → Nat) (ρ₁ ρ₂ : List ZFSet.{u}) (arg : VExpr) :
    ∀ (e : VExpr),
      eval T senv val (ρ₁ ++ ρ₂) (e.substAt ρ₁.length arg) =
        eval T senv val (ρ₁ ++ eval T senv val ρ₂ arg :: ρ₂) e
  | .bvar i => by
      simp only [VExpr.substAt]
      split
      · rename_i h
        simp [eval, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
      · split
        · rename_i _ h2
          have heq : i = ρ₁.length := beq_iff_eq.mp h2
          subst heq
          have hlift := eval_liftN T senv val [] ρ₁ ρ₂ arg
          simp only [List.nil_append, List.length_nil] at hlift
          rw [hlift]
          simp [eval, List.getD_eq_getElem?_getD]
        · rename_i h1 h2
          have hgt : ρ₁.length < i := by
            have hne : i ≠ ρ₁.length := fun h => h2 (beq_iff_eq.mpr h)
            omega
          simp only [eval, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega : ρ₁.length ≤ i - 1)]
          rw [List.getElem?_append_right (by omega : ρ₁.length ≤ i)]
          have hsub : i - ρ₁.length = (i - 1 - ρ₁.length) + 1 := by omega
          rw [hsub]; rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .app f a => by
      simp only [VExpr.substAt, eval]
      rw [eval_substAt T senv val ρ₁ ρ₂ arg f, eval_substAt T senv val ρ₁ ρ₂ arg a]
  | .lam A b => by
      simp only [VExpr.substAt, eval]
      rw [eval_substAt T senv val ρ₁ ρ₂ arg A]
      exact zLam_congr rfl fun x _ => eval_substAt T senv val (x :: ρ₁) ρ₂ arg b
  | .forallE A B => by
      simp only [VExpr.substAt, eval]
      rw [eval_substAt T senv val ρ₁ ρ₂ arg A]
      exact zPi_congr rfl fun x _ => eval_substAt T senv val (x :: ρ₁) ρ₂ arg B
  | .letE _ v b => by
      simp only [VExpr.substAt, eval]
      rw [eval_substAt T senv val ρ₁ ρ₂ arg v]
      exact eval_substAt T senv val (eval T senv val (ρ₁ ++ eval T senv val ρ₂ arg :: ρ₂) v :: ρ₁) ρ₂ arg b
  | .proj _ _ _ => rfl
  | .lit (.natVal _) => rfl
  | .lit (.strVal _) => rfl

theorem eval_inst.{u} {k : Nat} (T : FinUnivTower.{u} k) (senv : SemEnv.{u})
    (val : String → Nat) (ρ : List ZFSet.{u}) (arg b : VExpr) :
    eval T senv val ρ (b.inst arg) = eval T senv val (eval T senv val ρ arg :: ρ) b :=
  eval_substAt T senv val [] ρ arg b

/-- Level valuation induced by substituting `args` for `lparams` under `val`. -/
def instVal (lparams : List String) (args : List VLevel) (val : String → Nat) : String → Nat :=
  fun x => (VLevel.lookupParam lparams args x).eval val

/-- Level valuation binding `lparams` to concrete `Nat` values `ls` (defaulting to 0). -/
def bindLevels : List String → List Nat → String → Nat
  | p :: ps, n :: ns, x => if p == x then n else bindLevels ps ns x
  | _, _, _ => 0

theorem vlevel_eval_inst (lparams : List String) (args : List VLevel) (val : String → Nat) :
    ∀ u : VLevel, (u.inst lparams args).eval val = u.eval (instVal lparams args val)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vlevel_eval_inst lparams args val l]
  | .max l₁ l₂ => by
      simp [VLevel.inst, VLevel.eval, vlevel_eval_inst lparams args val l₁,
        vlevel_eval_inst lparams args val l₂]
  | .imax l₁ l₂ => by
      simp [VLevel.inst, VLevel.eval, vlevel_eval_inst lparams args val l₁,
        vlevel_eval_inst lparams args val l₂]
  | .param _ => rfl

theorem eval_instLevels.{u} {k : Nat} (T : FinUnivTower.{u} k) (senv : SemEnv.{u})
    (lparams : List String) (args : List VLevel) (val : String → Nat) (ρ : List ZFSet.{u}) :
    ∀ e : VExpr,
      eval T senv val ρ (e.instLevels lparams args) =
        eval T senv (instVal lparams args val) ρ e
  | .bvar _ => rfl
  | .sort u => by simp [VExpr.instLevels, eval, vlevel_eval_inst]
  | .const name ls => by
      simp only [VExpr.instLevels, eval, List.map_map]
      congr 1
      apply List.map_congr_left
      intro l _
      exact vlevel_eval_inst lparams args val l
  | .app f a => by
      simp only [VExpr.instLevels, eval]
      rw [eval_instLevels T senv lparams args val ρ f, eval_instLevels T senv lparams args val ρ a]
  | .lam A b => by
      simp only [VExpr.instLevels, eval]
      rw [eval_instLevels T senv lparams args val ρ A]
      exact zLam_congr rfl fun x _ => eval_instLevels T senv lparams args val (x :: ρ) b
  | .forallE A B => by
      simp only [VExpr.instLevels, eval]
      rw [eval_instLevels T senv lparams args val ρ A]
      exact zPi_congr rfl fun x _ => eval_instLevels T senv lparams args val (x :: ρ) B
  | .letE _ v b => by
      simp only [VExpr.instLevels, eval]
      rw [eval_instLevels T senv lparams args val ρ v]
      exact eval_instLevels T senv lparams args val
        (eval T senv (instVal lparams args val) ρ v :: ρ) b
  | .proj _ _ _ => rfl
  | .lit (.natVal _) => rfl
  | .lit (.strVal _) => rfl

theorem bindLevels_eq_instVal (lparams : List String) (args : List VLevel) (val : String → Nat)
    (hLen : args.length = lparams.length) :
    ∀ x, x ∈ lparams → bindLevels lparams (args.map (VLevel.eval val)) x = instVal lparams args val x := by
  induction lparams generalizing args with
  | nil => intro x hx; cases hx
  | cons p ps ih =>
      cases args with
      | nil => simp at hLen
      | cons a as =>
          intro x hx
          simp only [List.map_cons, bindLevels, instVal, VLevel.lookupParam]
          by_cases hpx : (p == x) = true
          · simp [hpx]
          · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
            have hx' : x ∈ ps := by
              rcases List.mem_cons.mp hx with rfl | hmem
              · simp at hpx
              · exact hmem
            exact ih as (by simpa using hLen) x hx'

theorem bindLevels_lt {k : Nat} (hk : 1 ≤ k) (lparams : List String) (ls : List Nat)
    (hls : ∀ n ∈ ls, n < k) : ∀ x, bindLevels lparams ls x < k := by
  induction lparams generalizing ls with
  | nil => intro x; simp [bindLevels]; omega
  | cons p ps ih =>
      cases ls with
      | nil => intro x; simp [bindLevels]; omega
      | cons n ns =>
          intro x
          simp only [bindLevels]
          split
          · exact hls n (List.mem_cons_self ..)
          · exact ih ns (fun m hm => hls m (List.mem_cons_of_mem _ hm)) x

/-! ### Closedness of Well-Typed Expressions (Enables `defnDecl` / `opaqueDecl` Extension) -/

/-- Non-recursive closedness predicate for a `String` literal's kernel expansion. -/
def StrLitClosedIn (env : Env) (s : String) : Prop :=
  env.containsName "String.ofList" = true ∧
  env.containsName "List.nil" = true ∧
  env.containsName "Char" = true ∧
  (s.toList ≠ [] → env.containsName "List.cons" = true ∧ env.containsName "Char.ofNat" = true)

/-- An expression only references constants declared in `env`, level params in `lparams`,
    and bound variables `< depth`. -/
def ExprClosedIn (env : Env) (lparams : List String) : Nat → VExpr → Prop
  | depth, .bvar i => i < depth
  | _, .sort u => u.WF lparams
  | _, .const name ls => env.containsName name = true ∧ ∀ u ∈ ls, u.WF lparams
  | depth, .app f a => ExprClosedIn env lparams depth f ∧ ExprClosedIn env lparams depth a
  | depth, .lam A b => ExprClosedIn env lparams depth A ∧ ExprClosedIn env lparams (depth + 1) b
  | depth, .forallE A B => ExprClosedIn env lparams depth A ∧ ExprClosedIn env lparams (depth + 1) B
  | depth, .letE A v b =>
      ExprClosedIn env lparams depth A ∧ ExprClosedIn env lparams depth v ∧
      ExprClosedIn env lparams (depth + 1) b
  | depth, .proj _ _ s => ExprClosedIn env lparams depth s
  | _, .lit (.natVal _) => True
  | _, .lit (.strVal s) => StrLitClosedIn env s

theorem exprClosedIn_expandStrLit {env : Env} {lparams : List String} {depth : Nat} {s : String}
    (h : ExprClosedIn env lparams depth (VExpr.expandStrLit s)) : StrLitClosedIn env s := by
  unfold VExpr.expandStrLit at h
  simp only [ExprClosedIn] at h
  refine ⟨h.1.1, ?_, ?_, ?_⟩
  · suffices ∀ cs : List Char,
        ExprClosedIn env lparams depth
          (cs.foldr (fun c acc => VExpr.apps (.const "List.cons" [.zero])
            [.const "Char" [], .app (.const "Char.ofNat" []) (.lit (.natVal c.toNat)), acc])
            (.app (.const "List.nil" [.zero]) (.const "Char" []))) →
        env.containsName "List.nil" = true ∧ env.containsName "Char" = true from
      (this s.toList h.2).1
    intro cs
    induction cs with
    | nil => intro hc; exact ⟨hc.1.1, hc.2.1⟩
    | cons _ _ ih => intro hc; exact ih hc.2
  · suffices ∀ cs : List Char,
        ExprClosedIn env lparams depth
          (cs.foldr (fun c acc => VExpr.apps (.const "List.cons" [.zero])
            [.const "Char" [], .app (.const "Char.ofNat" []) (.lit (.natVal c.toNat)), acc])
            (.app (.const "List.nil" [.zero]) (.const "Char" []))) →
        env.containsName "List.nil" = true ∧ env.containsName "Char" = true from
      (this s.toList h.2).2
    intro cs
    induction cs with
    | nil => intro hc; exact ⟨hc.1.1, hc.2.1⟩
    | cons _ _ ih => intro hc; exact ih hc.2
  · intro hne
    cases hcs : s.toList with
    | nil => exact False.elim (hne hcs)
    | cons c cs =>
        rw [hcs] at h
        simp only [List.foldr_cons, VExpr.apps, List.foldl, ExprClosedIn] at h
        exact ⟨h.2.1.1.1.1, h.2.1.2.1.1⟩

theorem ExprClosedIn.mono {env env' : Env} {lparams : List String}
    (hSub : ∀ c, env.containsName c = true → env'.containsName c = true) :
    ∀ {depth : Nat} {e : VExpr}, ExprClosedIn env lparams depth e → ExprClosedIn env' lparams depth e
  | _, .bvar _, h => h
  | _, .sort _, h => h
  | _, .const _ _, ⟨hc, hl⟩ => ⟨hSub _ hc, hl⟩
  | depth, .app f a, ⟨hf, ha⟩ =>
      ⟨ExprClosedIn.mono hSub (depth := depth) (e := f) hf,
       ExprClosedIn.mono hSub (depth := depth) (e := a) ha⟩
  | depth, .lam A b, ⟨hA, hb⟩ =>
      ⟨ExprClosedIn.mono hSub (depth := depth) (e := A) hA,
       ExprClosedIn.mono hSub (depth := depth + 1) (e := b) hb⟩
  | depth, .forallE A B, ⟨hA, hB⟩ =>
      ⟨ExprClosedIn.mono hSub (depth := depth) (e := A) hA,
       ExprClosedIn.mono hSub (depth := depth + 1) (e := B) hB⟩
  | depth, .letE A v b, ⟨hA, hv, hb⟩ =>
      ⟨ExprClosedIn.mono hSub (depth := depth) (e := A) hA,
       ExprClosedIn.mono hSub (depth := depth) (e := v) hv,
       ExprClosedIn.mono hSub (depth := depth + 1) (e := b) hb⟩
  | depth, .proj _ _ s, hs => ExprClosedIn.mono hSub (depth := depth) (e := s) hs
  | _, .lit (.natVal _), h => h
  | _, .lit (.strVal _), ⟨h1, h2, h3, h4⟩ =>
      ⟨hSub _ h1, hSub _ h2, hSub _ h3, fun hne => ⟨hSub _ (h4 hne).1, hSub _ (h4 hne).2⟩⟩

theorem vlevel_eval_congr {lparams : List String} {val₁ val₂ : String → Nat}
    (hVal : ∀ x, x ∈ lparams → val₁ x = val₂ x) :
    ∀ {u : VLevel}, u.WF lparams → u.eval val₁ = u.eval val₂
  | .zero, _ => rfl
  | .succ l, .succ hl => congrArg Nat.succ (vlevel_eval_congr hVal hl)
  | .max l₁ l₂, .max h1 h2 => by
      simp [VLevel.eval, vlevel_eval_congr hVal h1, vlevel_eval_congr hVal h2]
  | .imax l₁ l₂, .imax h1 h2 => by
      simp [VLevel.eval, vlevel_eval_congr hVal h1, vlevel_eval_congr hVal h2]
  | .param x, .param hx => hVal x hx

theorem eval_congr_closed.{u} {k : Nat} (T : FinUnivTower.{u} k)
    {env : Env} {lparams : List String} {senv₁ senv₂ : SemEnv.{u}} {val₁ val₂ : String → Nat}
    (hEnv : ∀ c, env.containsName c = true → senv₁ c = senv₂ c)
    (hVal : ∀ x, x ∈ lparams → val₁ x = val₂ x) :
    ∀ (depth : Nat) (ρ : List ZFSet.{u}) (e : VExpr), ExprClosedIn env lparams depth e →
      eval T senv₁ val₁ ρ e = eval T senv₂ val₂ ρ e
  | _, _, .bvar _, _ => rfl
  | _, _, .sort u, hu => by simp [eval, vlevel_eval_congr hVal hu]
  | _, _, .const name ls, ⟨hc, hls⟩ => by
      simp only [eval]
      rw [hEnv name hc]
      congr 1
      apply List.map_congr_left
      intro l hl
      exact vlevel_eval_congr hVal (hls l hl)
  | depth, ρ, .app f a, ⟨hf, ha⟩ => by
      simp only [eval]
      rw [eval_congr_closed T hEnv hVal depth ρ f hf, eval_congr_closed T hEnv hVal depth ρ a ha]
  | depth, ρ, .lam A b, ⟨hA, hb⟩ => by
      simp only [eval]
      rw [eval_congr_closed T hEnv hVal depth ρ A hA]
      exact zLam_congr rfl fun x _ => eval_congr_closed T hEnv hVal (depth + 1) (x :: ρ) b hb
  | depth, ρ, .forallE A B, ⟨hA, hB⟩ => by
      simp only [eval]
      rw [eval_congr_closed T hEnv hVal depth ρ A hA]
      exact zPi_congr rfl fun x _ => eval_congr_closed T hEnv hVal (depth + 1) (x :: ρ) B hB
  | depth, ρ, .letE _ v b, ⟨_, hv, hb⟩ => by
      simp only [eval]
      rw [eval_congr_closed T hEnv hVal depth ρ v hv]
      exact eval_congr_closed T hEnv hVal (depth + 1) (eval T senv₂ val₂ ρ v :: ρ) b hb
  | _, _, .proj _ _ _, _ => rfl
  | _, _, .lit (.natVal _), _ => rfl
  | _, _, .lit (.strVal s), ⟨h1, h2, h3, h4⟩ => by
      simp only [eval, evalStrLit]
      rw [hEnv "String.ofList" h1, hEnv "List.nil" h2, hEnv "Char" h3]
      congr 1
      cases hcs : s.toList with
      | nil => rfl
      | cons c cs =>
          have hne : s.toList ≠ [] := by rw [hcs]; exact List.cons_ne_nil c cs
          have ⟨hCons, hOfNat⟩ := h4 hne
          rw [hEnv "List.cons" hCons, hEnv "Char.ofNat" hOfNat]

/-- Evaluating a `depth`-closed expression ignores any bindings beyond the first `depth` entries. -/
theorem eval_closed_append.{u} {k : Nat} (T : FinUnivTower.{u} k) (senv : SemEnv.{u})
    (val : String → Nat) {env : Env} {lparams : List String} :
    ∀ (ρ₁ ρ₂ : List ZFSet.{u}) (e : VExpr),
      ExprClosedIn env lparams ρ₁.length e →
      eval T senv val (ρ₁ ++ ρ₂) e = eval T senv val ρ₁ e
  | ρ₁, ρ₂, .bvar i, hi => by
      simp only [eval, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  | _, _, .sort _, _ => rfl
  | _, _, .const _ _, _ => rfl
  | ρ₁, ρ₂, .app f a, ⟨hf, ha⟩ => by
      simp only [eval]
      rw [eval_closed_append T senv val ρ₁ ρ₂ f hf, eval_closed_append T senv val ρ₁ ρ₂ a ha]
  | ρ₁, ρ₂, .lam A b, ⟨hA, hb⟩ => by
      simp only [eval]
      rw [eval_closed_append T senv val ρ₁ ρ₂ A hA]
      exact zLam_congr rfl fun x _ => eval_closed_append T senv val (x :: ρ₁) ρ₂ b hb
  | ρ₁, ρ₂, .forallE A B, ⟨hA, hB⟩ => by
      simp only [eval]
      rw [eval_closed_append T senv val ρ₁ ρ₂ A hA]
      exact zPi_congr rfl fun x _ => eval_closed_append T senv val (x :: ρ₁) ρ₂ B hB
  | ρ₁, ρ₂, .letE _ v b, ⟨_, hv, hb⟩ => by
      simp only [eval]
      rw [eval_closed_append T senv val ρ₁ ρ₂ v hv]
      exact eval_closed_append T senv val (eval T senv val ρ₁ v :: ρ₁) ρ₂ b hb
  | _, _, .proj _ _ _, _ => rfl
  | _, _, .lit (.natVal _), _ => rfl
  | _, _, .lit (.strVal _), _ => rfl

theorem eval_closed_nil.{u} {k : Nat} (T : FinUnivTower.{u} k) (senv : SemEnv.{u})
    (val : String → Nat) {env : Env} {lparams : List String} {e : VExpr}
    (hClosed : ExprClosedIn env lparams 0 e) (ρ : List ZFSet.{u}) :
    eval T senv val ρ e = eval T senv val [] e :=
  eval_closed_append T senv val [] ρ e hClosed

private theorem lookupType_lt_length :
    ∀ {ctx : Context} {i : Nat} {ty : VExpr}, ctx.lookupType i = some ty → i < ctx.length
  | [], _, _, h => by simp [Context.lookupType] at h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: rest, i + 1, _, h => by
      simp only [Context.lookupType, Option.map_eq_some_iff] at h
      obtain ⟨_, h', _⟩ := h
      exact Nat.succ_lt_succ (lookupType_lt_length h')

/-- Every well-typed expression is closed in its environment, level parameters, and context depth! -/
theorem hasType_exprClosed {bound env lparams ctx e ty}
    (h : HasType bound env lparams ctx e ty) : ExprClosedIn env lparams ctx.length e :=
  @HasType.rec bound env lparams
    (motive_1 := fun ctx e _ _ => ExprClosedIn env lparams ctx.length e)
    (motive_2 := fun _ _ _ _ _ => True)
    (fun hLk => lookupType_lt_length hLk)
    (fun hu => hu.1)
    (fun hLk _ hArgs => ⟨by simp [Env.containsName, hLk], fun u hu => (hArgs u hu).1⟩)
    (fun _ _ ihf iha => ⟨ihf, iha⟩)
    (fun _ _ ihA ihb => ⟨ihA, ihb⟩)
    (fun _ _ ihA ihB => ⟨ihA, ihB⟩)
    (fun _ _ _ ihA ihv ihb => ⟨ihA, ihv, ihb⟩)
    (fun _ _ _ _ _ _ _ _ ihs => ihs)
    (fun _ _ _ _ _ _ _ _ ihs _ => ihs)
    (fun _ _ => trivial)
    (fun _ ih => exprClosedIn_expandStrLit ih)
    (fun _ _ ihe _ => ihe)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    ctx e ty h

/-! ### Semantic Soundness of All 22 Prelude Constants -/

/-- Soundness invariant linking a syntactic `Env` with its semantic interpretation `senv`. -/
structure EnvSound.{u} {k : Nat} (T : FinUnivTower.{u} k) (env : Env) (senv : SemEnv.{u}) : Prop where
  prelude_agree : ∀ name, Prelude.leanPreludeEnv.containsName name = true →
    senv name = preludeSemEnv T name
  lookup_ind : ∀ name, env.lookupInductive name = Prelude.leanPreludeEnv.lookupInductive name
  const_closed : ∀ name info, env.lookupConst name = some info →
    ExprClosedIn env info.lparams 0 info.type ∧
    (∀ v, info.value? = some v → ExprClosedIn env info.lparams 0 v)
  const_sound : ∀ name info args lparams val,
    env.lookupConst name = some info →
    args.length = info.lparams.length →
    (∀ u ∈ args, u.Valid (some k) lparams) →
    (∀ x, val x < k) →
    let tySem := eval T senv val [] (info.type.instLevels info.lparams args)
    senv name (args.map (VLevel.eval val)) ∈ᶻ tySem ∧
    GoodSet T.U tySem ∧
    (∀ body, info.value? = some body →
      senv name (args.map (VLevel.eval val)) =
        eval T senv val [] (body.instLevels info.lparams args))

/-! #### Auxiliary Lemmas for `zIffFn`, `zEqFn`, `zNonemptyFn`, `zNatSuccFn`, `zQuotFn`, `zQuotMkFn` -/

theorem zIffVal_mem_propSet.{u} (a b : ZFSet.{u}) : zIffVal a b ∈ᶻ propSet := by
  unfold zIffVal propSet; split <;> rw [mem_upair]
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem zEqVal_mem_propSet.{u} (a b : ZFSet.{u}) : zEqVal a b ∈ᶻ propSet := by
  unfold zEqVal propSet; split <;> rw [mem_upair]
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem zNonemptyVal_mem_propSet.{u} (A : ZFSet.{u}) : zNonemptyVal A ∈ᶻ propSet := by
  unfold zNonemptyVal propSet; split <;> rw [mem_upair]
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem zIffFn_app.{u} {a b : ZFSet.{u}} (ha : a ∈ᶻ propSet) (hb : b ∈ᶻ propSet) :
    zApp (zApp zIffFn a) b = zIffVal a b := by
  unfold zIffFn
  rw [zApp_zLam ha, zApp_zLam hb]

theorem zLam_eq_rawGraph.{u} {A : ZFSet.{u}} {f : ZFSet.{u} → ZFSet.{u}}
    (h : ¬ ∀ a, a ∈ᶻ A → f a = one) : zLam A f = rawGraph A f := by
  unfold zLam; exact ite_eq_right h

theorem zIffFn_mem_inv.{u} {a b x : ZFSet.{u}} (hx : x ∈ᶻ zApp (zApp zIffFn a) b) :
    a ∈ᶻ propSet ∧ b ∈ᶻ propSet ∧ a = b := by
  have hInnerNe : ∀ p : ZFSet.{u}, zLam propSet (fun q => zIffVal p q) ≠ one := by
    intro p h
    have hp : zApp (zLam propSet (fun q => zIffVal p q)) falseSet = zIffVal p falseSet :=
      zApp_zLam (by rw [propSet, mem_upair]; exact Or.inl rfl)
    rw [h] at hp
    unfold zApp at hp; rw [ite_eq_left rfl] at hp
    have hmem : zIffVal p falseSet ∈ᶻ propSet := zIffVal_mem_propSet p falseSet
    rw [← hp] at hmem
    exact one_not_mem_propSet hmem
  have hOuterNe : zIffFn.{u} ≠ one := by
    intro h
    have hp : zApp zIffFn.{u} falseSet = zLam propSet (fun q => zIffVal falseSet q) :=
      zApp_zLam (by rw [propSet, mem_upair]; exact Or.inl rfl)
    rw [h] at hp
    unfold zApp at hp; rw [ite_eq_left rfl] at hp
    exact hInnerNe falseSet hp.symm
  have ha : a ∈ᶻ propSet := by
    apply Classical.byContradiction; intro hna
    have h1 : zApp zIffFn.{u} a = empty := by
      unfold zApp; rw [ite_eq_right hOuterNe]
      have hnot : ¬ ∀ p, p ∈ᶻ propSet.{u} → zLam propSet (fun q => zIffVal p q) = one :=
        fun hall => hInnerNe falseSet (hall falseSet (by rw [propSet, mem_upair]; exact Or.inl rfl))
      have hgr : zIffFn.{u} = rawGraph propSet (fun p => zLam propSet (fun q => zIffVal p q)) :=
        zLam_eq_rawGraph hnot
      rw [hgr]
      unfold rawApp
      have hnex : ¬ ∃ y, pair a y ∈ᶻ rawGraph propSet (fun p => zLam propSet (fun q => zIffVal p q)) := by
        rintro ⟨y, hy⟩
        rw [mem_rawGraph] at hy
        obtain ⟨p, hp, hpeq⟩ := hy
        obtain ⟨rfl, _⟩ := pair_inj hpeq
        exact hna hp
      rw [dite_eq_right hnex]
    rw [h1] at hx
    have h2 : zApp empty.{u} b = empty := by
      unfold zApp; rw [ite_eq_right one_ne_empty.symm]
      unfold rawApp
      have hnex : ¬ ∃ y, pair b y ∈ᶻ empty.{u} := fun ⟨_, hy⟩ => not_mem_empty _ hy
      rw [dite_eq_right hnex]
    rw [h2] at hx
    exact not_mem_empty _ hx
  have hb : b ∈ᶻ propSet := by
    apply Classical.byContradiction; intro hnb
    have h1 : zApp zIffFn.{u} a = zLam propSet (fun q => zIffVal a q) := zApp_zLam ha
    rw [h1] at hx
    have h2 : zApp (zLam propSet (fun q => zIffVal a q)) b = empty := by
      unfold zApp; rw [ite_eq_right (hInnerNe a)]
      unfold zLam
      have hnot : ¬ ∀ q, q ∈ᶻ propSet.{u} → zIffVal a q = one := by
        intro hall
        have hm := zIffVal_mem_propSet a falseSet
        rw [hall falseSet (by rw [propSet, mem_upair]; exact Or.inl rfl)] at hm
        exact one_not_mem_propSet hm
      rw [ite_eq_right hnot]
      unfold rawApp
      have hnex : ¬ ∃ y, pair b y ∈ᶻ rawGraph propSet (fun q => zIffVal a q) := by
        rintro ⟨y, hy⟩
        rw [mem_rawGraph] at hy
        obtain ⟨q, hq, hpeq⟩ := hy
        obtain ⟨rfl, _⟩ := pair_inj hpeq
        exact hnb hq
      rw [dite_eq_right hnex]
    rw [h2] at hx
    exact not_mem_empty _ hx
  rw [zIffFn_app ha hb] at hx
  unfold zIffVal at hx
  by_cases hab : a = b
  · exact ⟨ha, hb, hab⟩
  · rw [ite_eq_right hab] at hx
    exact False.elim (not_mem_empty _ hx)

theorem zNonemptyFn_mem_inv.{u} {U A x : ZFSet.{u}} (hF : falseSet ∈ᶻ U)
    (hx : x ∈ᶻ zApp (zNonemptyFn U) A) : A ∈ᶻ U ∧ ∃ y, y ∈ᶻ A := by
  have hNe : zNonemptyFn U ≠ one := by
    intro h
    have hp : zApp (zNonemptyFn U) falseSet = zNonemptyVal falseSet := zApp_zLam hF
    rw [h] at hp
    unfold zApp at hp; rw [ite_eq_left rfl] at hp
    have hm := zNonemptyVal_mem_propSet falseSet.{u}
    rw [← hp] at hm
    exact one_not_mem_propSet hm
  have hA : A ∈ᶻ U := by
    apply Classical.byContradiction; intro hnA
    have h1 : zApp (zNonemptyFn U) A = empty := by
      unfold zApp; rw [ite_eq_right hNe]
      unfold zNonemptyFn zLam
      have hnot : ¬ ∀ B, B ∈ᶻ U → zNonemptyVal B = one := by
        intro hall
        have hm := zNonemptyVal_mem_propSet falseSet.{u}
        rw [hall falseSet hF] at hm
        exact one_not_mem_propSet hm
      rw [ite_eq_right hnot]
      unfold rawApp
      have hnex : ¬ ∃ y, pair A y ∈ᶻ rawGraph U zNonemptyVal := by
        rintro ⟨y, hy⟩
        rw [mem_rawGraph] at hy
        obtain ⟨B, hB, hpeq⟩ := hy
        obtain ⟨rfl, _⟩ := pair_inj hpeq
        exact hnA hB
      rw [dite_eq_right hnex]
    rw [h1] at hx
    exact not_mem_empty _ hx
  have happ : zApp (zNonemptyFn U) A = zNonemptyVal A := zApp_zLam hA
  rw [happ] at hx
  unfold zNonemptyVal at hx
  by_cases hex : ∃ y, y ∈ᶻ A
  · exact ⟨hA, hex⟩
  · rw [ite_eq_right hex] at hx
    exact False.elim (not_mem_empty _ hx)

theorem zNonemptyFn_app.{u} {U α : ZFSet.{u}} (hα : α ∈ᶻ U) :
    zApp (zNonemptyFn U) α = zNonemptyVal α :=
  zApp_zLam hα

theorem zEqFn_app.{u} {U α a b : ZFSet.{u}} (hα : α ∈ᶻ U) (ha : a ∈ᶻ α) (hb : b ∈ᶻ α) :
    zApp (zApp (zApp (zEqFn U) α) a) b = zEqVal a b := by
  unfold zEqFn
  rw [zApp_zLam hα, zApp_zLam ha, zApp_zLam hb]

theorem zQuotFn_app.{u} {U α r : ZFSet.{u}}
    (hα : α ∈ᶻ U) (hr : r ∈ᶻ zPi α (fun _ => zPi α (fun _ => propSet))) :
    zApp (zApp (zQuotFn U) α) r = zQuot α r := by
  unfold zQuotFn
  rw [zApp_zLam hα, zApp_zLam hr]

theorem zQuotMkFn_app.{u} {U α r a : ZFSet.{u}}
    (hα : α ∈ᶻ U) (hr : r ∈ᶻ zPi α (fun _ => zPi α (fun _ => propSet))) (ha : a ∈ᶻ α) :
    zApp (zApp (zApp (zQuotMkFn U) α) r) a = zQuotMk α r a := by
  unfold zQuotMkFn
  rw [zApp_zLam hα, zApp_zLam hr, zApp_zLam ha]

theorem zNatSuccFn_app.{u} {n : ZFSet.{u}} (hn : n ∈ᶻ natSet) :
    zApp zNatSuccFn n = pair one n :=
  zApp_zLam hn

theorem zPi_prop_self.{u} {a : ZFSet.{u}} (ha : a ∈ᶻ propSet) :
    zPi a (fun _ => a) = trueSet := by
  rw [propSet, mem_upair] at ha
  rw [zPi_eq_trueSet_iff]
  rcases ha with rfl | rfl
  · intro x hx; exact False.elim (not_mem_empty _ hx)
  · intro _ _; rfl

theorem zEqVal_eq_trueSet_of_mem.{u} {a b x : ZFSet.{u}} (hx : x ∈ᶻ zEqVal a b) :
    a = b ∧ x = one := by
  unfold zEqVal at hx
  by_cases hab : a = b
  · rw [ite_eq_left hab, trueSet, mem_singleton] at hx
    exact ⟨hab, hx⟩
  · rw [ite_eq_right hab] at hx
    exact False.elim (not_mem_empty _ hx)

theorem zIffVal_eq_trueSet_of_mem.{u} {a b x : ZFSet.{u}} (hx : x ∈ᶻ zIffVal a b) :
    a = b ∧ x = one :=
  zEqVal_eq_trueSet_of_mem hx

theorem mem_propSet_of_inhabited.{u} {P x : ZFSet.{u}} (hP : P ∈ᶻ propSet) (hx : x ∈ᶻ P) :
    P = trueSet := by
  rw [propSet, mem_upair] at hP
  rcases hP with rfl | rfl
  · exact False.elim (not_mem_empty _ hx)
  · rfl

theorem zLam_sound.{u} {k : Nat} (T : FinUnivTower.{u} k)
    {A : ZFSet.{u}} {B body : ZFSet.{u} → ZFSet.{u}}
    (h : ∀ a, a ∈ᶻ A → body a ∈ᶻ B a ∧ GoodSet T.U (B a)) :
    zLam A body ∈ᶻ zPi A B ∧ GoodSet T.U (zPi A B) :=
  ⟨zLam_mem_zPi (fun a ha => T.goodSet_isSemType (h a ha).2) (fun a ha => (h a ha).1),
   .zPi (fun a ha => (h a ha).2)⟩

theorem one_sound.{u} {k : Nat} (T : FinUnivTower.{u} k) {P : ZFSet.{u}} (h : P = trueSet) :
    one ∈ᶻ P ∧ GoodSet T.U P := by
  rw [h]; exact ⟨one_mem_trueSet, .trueSet⟩

/-! #### Decidable Closedness Checker for Prelude Types -/

def vlevelWFb (lparams : List String) : VLevel → Bool
  | .zero => true
  | .succ l => vlevelWFb lparams l
  | .max l₁ l₂ => vlevelWFb lparams l₁ && vlevelWFb lparams l₂
  | .imax l₁ l₂ => vlevelWFb lparams l₁ && vlevelWFb lparams l₂
  | .param x => lparams.contains x

theorem vlevelWF_of_bool {lparams : List String} :
    ∀ {u : VLevel}, vlevelWFb lparams u = true → u.WF lparams
  | .zero, _ => .zero
  | .succ l, h => .succ (vlevelWF_of_bool h)
  | .max l₁ l₂, h => by
      simp only [vlevelWFb, Bool.and_eq_true] at h
      exact .max (vlevelWF_of_bool h.1) (vlevelWF_of_bool h.2)
  | .imax l₁ l₂, h => by
      simp only [vlevelWFb, Bool.and_eq_true] at h
      exact .imax (vlevelWF_of_bool h.1) (vlevelWF_of_bool h.2)
  | .param x, h => by
      simp only [vlevelWFb, List.contains_eq_mem, decide_eq_true_eq] at h
      exact .param h

def exprClosedInb (env : Env) (lparams : List String) : Nat → VExpr → Bool
  | depth, .bvar i => decide (i < depth)
  | _, .sort u => vlevelWFb lparams u
  | _, .const name ls => env.containsName name && ls.all (vlevelWFb lparams)
  | depth, .app f a => exprClosedInb env lparams depth f && exprClosedInb env lparams depth a
  | depth, .lam A b => exprClosedInb env lparams depth A && exprClosedInb env lparams (depth + 1) b
  | depth, .forallE A B =>
      exprClosedInb env lparams depth A && exprClosedInb env lparams (depth + 1) B
  | depth, .letE A v b =>
      exprClosedInb env lparams depth A && exprClosedInb env lparams depth v &&
      exprClosedInb env lparams (depth + 1) b
  | depth, .proj _ _ s => exprClosedInb env lparams depth s
  | _, .lit (.natVal _) => true
  | _, .lit (.strVal s) =>
      env.containsName "String.ofList" &&
      env.containsName "List.nil" &&
      env.containsName "Char" &&
      (s.toList.isEmpty || (env.containsName "List.cons" && env.containsName "Char.ofNat"))

theorem exprClosedIn_of_bool {env : Env} {lparams : List String} :
    ∀ {depth : Nat} {e : VExpr}, exprClosedInb env lparams depth e = true → ExprClosedIn env lparams depth e
  | depth, .bvar i, h => by simpa [exprClosedInb, ExprClosedIn] using h
  | _, .sort _, h => vlevelWF_of_bool h
  | _, .const _ _, h => by
      simp only [exprClosedInb, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨h.1, fun u hu => vlevelWF_of_bool (h.2 u hu)⟩
  | depth, .app f a, h => by
      simp only [exprClosedInb, Bool.and_eq_true] at h
      exact ⟨exprClosedIn_of_bool (depth := depth) (e := f) h.1,
             exprClosedIn_of_bool (depth := depth) (e := a) h.2⟩
  | depth, .lam A b, h => by
      simp only [exprClosedInb, Bool.and_eq_true] at h
      exact ⟨exprClosedIn_of_bool (depth := depth) (e := A) h.1,
             exprClosedIn_of_bool (depth := depth + 1) (e := b) h.2⟩
  | depth, .forallE A B, h => by
      simp only [exprClosedInb, Bool.and_eq_true] at h
      exact ⟨exprClosedIn_of_bool (depth := depth) (e := A) h.1,
             exprClosedIn_of_bool (depth := depth + 1) (e := B) h.2⟩
  | depth, .letE A v b, h => by
      simp only [exprClosedInb, Bool.and_eq_true] at h
      exact ⟨exprClosedIn_of_bool (depth := depth) (e := A) h.1.1,
             exprClosedIn_of_bool (depth := depth) (e := v) h.1.2,
             exprClosedIn_of_bool (depth := depth + 1) (e := b) h.2⟩
  | depth, .proj _ _ s, h => exprClosedIn_of_bool (depth := depth) (e := s) h
  | _, .lit (.natVal _), _ => trivial
  | _, .lit (.strVal s), h => by
      simp only [exprClosedInb, Bool.and_eq_true, Bool.or_eq_true] at h
      refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun hne => ?_⟩
      rcases h.2 with hEmpty | hBoth
      · cases hcs : s.toList with
        | nil => exact False.elim (hne hcs)
        | cons _ _ => rw [hcs] at hEmpty; cases hEmpty
      · exact hBoth

/-! #### Exact Classification of `Prelude.leanPreludeEnv.lookupConst` -/

private def preludeNames : List String :=
  [ "Classical.choice", "Quot.sound", "propext",
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
    "Nat", "Nat.rec", "Nat.zero", "Nat.succ",
    "Nonempty", "Nonempty.rec", "Nonempty.intro",
    "Eq", "Eq.rec", "Eq.refl",
    "Iff", "Iff.rec", "Iff.intro",
    "False", "False.rec" ]

private theorem decl_lookupConst_mem_declaredNames {d : Decl} {name : String} {info : ConstInfo}
    (h : d.lookupConst name = some info) : name ∈ d.declaredNames := by
  cases d with
  | axiomDecl n _ _ =>
      simp only [Decl.lookupConst, Decl.declaredNames] at h ⊢
      split at h <;> simp_all
  | defnDecl n _ _ _ =>
      simp only [Decl.lookupConst, Decl.declaredNames] at h ⊢
      split at h <;> simp_all
  | opaqueDecl n _ _ _ =>
      simp only [Decl.lookupConst, Decl.declaredNames] at h ⊢
      split at h <;> simp_all
  | quotDecl =>
      simp only [Decl.lookupConst, QuotSpec.lookup, Decl.declaredNames, QuotSpec.names] at h ⊢
      split at h <;> simp_all
  | inductDecl block =>
      simp only [Decl.lookupConst, Decl.declaredNames, MutualInductiveSpec.declaredNames] at h ⊢
      suffices ∀ (tIdx : Nat) (ts : List InductiveTypeSpec),
          Decl.lookupConst.go name block tIdx ts = some info →
          name ∈ ts.flatMap InductiveTypeSpec.declaredNames from this 0 block.types h
      intro tIdx ts
      induction ts generalizing tIdx with
      | nil => intro h; simp [Decl.lookupConst.go] at h
      | cons t rest ih =>
          intro h
          unfold Decl.lookupConst.go at h
          simp only [List.flatMap_cons, List.mem_append, InductiveTypeSpec.declaredNames, List.mem_cons]
          by_cases h1 : (t.name == name) = true
          · exact Or.inl (Or.inl (beq_iff_eq.mp h1).symm)
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h2 : (t.recName == name) = true
          · exact Or.inl (Or.inr (Or.inl (beq_iff_eq.mp h2).symm))
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
          cases hFind : t.ctors.find? (fun c => c.name == name) with
          | some c =>
              have hMem := List.mem_of_find?_eq_some hFind
              have hPred := List.find?_some hFind
              exact Or.inl (Or.inr (Or.inr (List.mem_map.mpr ⟨c, hMem, beq_iff_eq.mp hPred⟩)))
          | none =>
              rw [hFind] at h
              exact Or.inr (ih (tIdx + 1) h)

private theorem env_lookupConst_mem_names {env : Env} {name : String} {info : ConstInfo}
    (h : env.lookupConst name = some info) : name ∈ env.flatMap Decl.declaredNames := by
  induction env with
  | nil => simp [Env.lookupConst] at h
  | cons d rest ih =>
      simp only [Env.lookupConst] at h
      simp only [List.flatMap_cons, List.mem_append]
      cases hD : d.lookupConst name with
      | some info' => exact Or.inl (decl_lookupConst_mem_declaredNames hD)
      | none => rw [hD] at h; exact Or.inr (ih h)

private theorem leanPreludeEnv_lookupConst_mem_names {name : String} {info : ConstInfo}
    (h : Prelude.leanPreludeEnv.lookupConst name = some info) :
    name ∈ preludeNames :=
  env_lookupConst_mem_names h

private theorem prelude_const_closed_all :
    ∀ name ∈ preludeNames, ∀ info, Prelude.leanPreludeEnv.lookupConst name = some info →
      ExprClosedIn Prelude.leanPreludeEnv info.lparams 0 info.type ∧ info.value? = none := by
  intro name hmem
  simp only [preludeNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · intro info hLk
    have hEq : info = _ := Option.some.inj hLk.symm
    subst hEq
    exact ⟨exprClosedIn_of_bool (by decide), rfl⟩

/-! #### Soundness Proof for Each of the 22 Prelude Constants -/

private theorem zNatRec_mem.{u} {k : Nat} (T : FinUnivTower.{u} k)
    {luRec : Nat} {m z s : ZFSet.{u}}
    (hm : m ∈ᶻ zPi natSet (fun _ => T.uAt luRec))
    (hz : z ∈ᶻ zApp m (natCode 0))
    (hs : s ∈ᶻ zPi natSet (fun n => zPi (zApp m n) (fun _ => zApp m (pair one n)))) :
    ∀ n : Nat, zNatRec z s n ∈ᶻ zApp m (natCode n)
  | 0 => hz
  | n + 1 => by
      simp only [zNatRec]
      have hn : natCode.{u} n ∈ᶻ natSet.{u} := mem_natSet.mpr ⟨n, rfl⟩
      have hs1 := zApp_mem hs hn
      have ih := zNatRec_mem T hm hz hs n
      have hs2 := zApp_mem hs1 ih
      exact hs2

private theorem goal_of_eq.{u} {k : Nat} (T : FinUnivTower.{u} k)
    {v : ZFSet.{u}} {senv : SemEnv.{u}} {val : String → Nat} {e₁ e₂ : VExpr}
    (heq : e₁ = e₂)
    (h : v ∈ᶻ eval T senv val [] e₂ ∧ GoodSet T.U (eval T senv val [] e₂)) :
    v ∈ᶻ eval T senv val [] e₁ ∧ GoodSet T.U (eval T senv val [] e₁) :=
  heq ▸ h

/-- **Soundness of `Prelude.leanPreludeEnv` in any `k`-level tower `T` (`k ≥ 1`)**:
    all 22 prelude constants (`False`, `Iff`, `Eq`, `Nonempty`, `Nat`, `Quot`, `propext`,
    `Quot.sound`, `Classical.choice`, plus all constructors and recursors) satisfy their
    exact Lean 4 kernel types inside `T`! -/
theorem preludeEnvSound.{u} {k : Nat} (T : FinUnivTower.{u} k) (hk : 1 ≤ k) :
    EnvSound T Prelude.leanPreludeEnv (preludeSemEnv T) where
  prelude_agree := fun _ _ => rfl
  lookup_ind := fun _ => rfl
  const_closed := fun name info hLk => by
    have h := prelude_const_closed_all name (leanPreludeEnv_lookupConst_mem_names hLk) info hLk
    exact ⟨h.1, fun _ hv => by rw [h.2] at hv; cases hv⟩
  const_sound := fun name info args _ val hLk hLen _ _ => by
    have hMem := leanPreludeEnv_lookupConst_mem_names hLk
    have hNoVal := (prelude_const_closed_all name hMem info hLk).2
    suffices hPair :
        preludeSemEnv T name (args.map (VLevel.eval val)) ∈ᶻ
          eval T (preludeSemEnv T) val [] (info.type.instLevels info.lparams args) ∧
        GoodSet T.U (eval T (preludeSemEnv T) val [] (info.type.instLevels info.lparams args)) from
      ⟨hPair.1, hPair.2, fun _ hv => by rw [hNoVal] at hv; cases hv⟩
    simp only [preludeNames, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    -- 1. Classical.choice
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | _⟩ <;> simp at hLen
      apply goal_of_eq T (e₂ :=
        .forallE (.sort u) (.forallE (.app (.const "Nonempty" [u]) (.bvar 0)) (.bvar 1))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, zChoiceFn, eval,
        List.getD_cons_zero, List.getD_cons_succ]
      apply zLam_sound T; intro α hα
      rw [zNonemptyFn_app hα]
      apply zLam_sound T; intro _ hne
      unfold zNonemptyVal at hne
      by_cases hex : ∃ x, x ∈ᶻ α
      · exact ⟨zChoice_mem hex, T.uAt_elem_good _ hα⟩
      · rw [ite_eq_right hex] at hne; exact False.elim (not_mem_empty _ hne)
    -- 2. Quot.sound
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | _⟩ <;> simp at hLen
      apply goal_of_eq T (e₂ :=
        .forallE (.sort u)
          (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
            (.forallE (.bvar 1)
              (.forallE (.bvar 2)
                (.forallE (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
                  (.app (.app (.app (.const "Eq" [u])
                    (.app (.app (.const "Quot" [u]) (.bvar 4)) (.bvar 3)))
                    (.app (.app (.app (.const "Quot.mk" [u]) (.bvar 4)) (.bvar 3)) (.bvar 2)))
                    (.app (.app (.app (.const "Quot.mk" [u]) (.bvar 4)) (.bvar 3)) (.bvar 1)))))))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, eval, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, T.uAt_zero]
      apply one_sound T
      rw [zPi_eq_trueSet_iff]; intro α hα
      rw [zPi_eq_trueSet_iff]; intro r hr
      rw [zPi_eq_trueSet_iff]; intro a ha
      rw [zPi_eq_trueSet_iff]; intro b hb
      rw [zPi_eq_trueSet_iff]; intro _ hrel
      rw [zQuotFn_app hα hr, zQuotMkFn_app hα hr ha, zQuotMkFn_app hα hr hb]
      rw [zEqFn_app (uAt_zQuot_closed_any T _ hα hr) (zQuotMk_mem ha) (zQuotMk_mem hb)]
      have hRa : zApp r a ∈ᶻ zPi α (fun _ => propSet) := zApp_mem hr ha
      have hRabMem : zApp (zApp r a) b ∈ᶻ propSet := zApp_mem hRa hb
      have hRab : zApp (zApp r a) b = trueSet := mem_propSet_of_inhabited hRabMem hrel
      have hSem : SemRel r a b := (semRel_iff_zApp hr ha hb).mpr hRab
      unfold zEqVal; rw [ite_eq_left (zQuotMk_sound ha hb hSem)]
    -- 3. propext
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | _ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ :=
        .forallE .prop
          (.forallE .prop
            (.forallE (.app (.app (.const "Iff" []) (.bvar 1)) (.bvar 0))
              (.app (.app (.app (.const "Eq" [.one]) .prop) (.bvar 2)) (.bvar 1))))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, eval, VLevel.one, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, T.uAt_zero]
      apply one_sound T
      rw [zPi_eq_trueSet_iff]; intro a ha
      rw [zPi_eq_trueSet_iff]; intro b hb
      rw [zPi_eq_trueSet_iff]; intro _ hiff
      rw [zIffFn_app ha hb] at hiff
      have ⟨hab, _⟩ := zIffVal_eq_trueSet_of_mem hiff
      rw [zEqFn_app (uAt_propSet_mem_one T hk) ha hb]
      unfold zEqVal; rw [ite_eq_left hab]
    -- 4. Quot
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | _⟩ <;> simp at hLen
      apply goal_of_eq T (e₂ :=
        .forallE (.sort u)
          (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
            (.sort u))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, zQuotFn, eval, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, T.uAt_zero]
      apply zLam_sound T; intro α hα
      apply zLam_sound T; intro r hr
      exact ⟨uAt_zQuot_closed_any T _ hα hr, T.uAt_good _⟩
    -- 5. Quot.mk
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | _⟩ <;> simp at hLen
      apply goal_of_eq T (e₂ :=
        .forallE (.sort u)
          (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
            (.forallE (.bvar 1)
              (.app (.app (.const "Quot" [u]) (.bvar 2)) (.bvar 1))))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, zQuotMkFn, eval, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, T.uAt_zero]
      apply zLam_sound T; intro α hα
      apply zLam_sound T; intro r hr
      apply zLam_sound T; intro a ha
      rw [zQuotFn_app hα hr]
      exact ⟨zQuotMk_mem ha, .zQuot α r⟩
    -- 6. Quot.lift
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at hLen
      apply goal_of_eq T (e₂ :=
        .forallE (.sort u)
          (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
            (.forallE (.sort v)
              (.forallE (.forallE (.bvar 2) (.bvar 1))
                (.forallE
                  (.forallE (.bvar 3)
                    (.forallE (.bvar 4)
                      (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                        (.app (.app (.app (.const "Eq" [v]) (.bvar 4))
                          (.app (.bvar 3) (.bvar 2)))
                          (.app (.bvar 3) (.bvar 1))))))
                  (.forallE (.app (.app (.const "Quot" [u]) (.bvar 4)) (.bvar 3))
                    (.bvar 3))))))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, zQuotLiftFn, eval, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, T.uAt_zero]
      apply zLam_sound T; intro α hα
      apply zLam_sound T; intro r hr
      apply zLam_sound T; intro β hβ
      apply zLam_sound T; intro f hf
      have hCongr :
          zPi α (fun a => zPi α (fun b => zPi (zApp (zApp r a) b) (fun _ => zEqVal (zApp f a) (zApp f b)))) =
          zPi α (fun a => zPi α (fun b => zPi (zApp (zApp r a) b) (fun _ =>
            zApp (zApp (zApp (zEqFn (T.uAt (v.eval val))) β) (zApp f a)) (zApp f b)))) := by
        apply zPi_congr rfl; intro a ha
        apply zPi_congr rfl; intro b hb
        apply zPi_congr rfl; intro _ _
        exact (zEqFn_app hβ (zApp_mem hf ha) (zApp_mem hf hb)).symm
      rw [← hCongr]
      apply zLam_sound T; intro _ _
      rw [zQuotFn_app hα hr]
      apply zLam_sound T; intro q hq
      exact ⟨zQuotLift_mem hf hq, T.uAt_elem_good _ hβ⟩
    -- 7. Quot.ind
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | _⟩ <;> simp at hLen
      apply goal_of_eq T (e₂ :=
        .forallE (.sort u)
          (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
            (.forallE (.forallE (.app (.app (.const "Quot" [u]) (.bvar 1)) (.bvar 0)) .prop)
              (.forallE
                (.forallE (.bvar 2)
                  (.app (.bvar 1) (.app (.app (.app (.const "Quot.mk" [u]) (.bvar 3)) (.bvar 2)) (.bvar 0))))
                (.forallE (.app (.app (.const "Quot" [u]) (.bvar 3)) (.bvar 2))
                  (.app (.bvar 2) (.bvar 0))))))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, eval, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, T.uAt_zero]
      apply one_sound T
      rw [zPi_eq_trueSet_iff]; intro α hα
      rw [zPi_eq_trueSet_iff]; intro r hr
      rw [zQuotFn_app hα hr]
      rw [zPi_eq_trueSet_iff]; intro β hβ
      rw [zPi_eq_trueSet_iff]; intro h hmem
      rw [zPi_eq_trueSet_iff]; intro q hq
      obtain ⟨a, ha, rfl⟩ := zQuot_exists_rep hq
      have hApp := zApp_mem hmem ha
      rw [zQuotMkFn_app hα hr ha] at hApp
      exact mem_propSet_of_inhabited (zApp_mem hβ hq) hApp
    -- 8. Nat
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | _ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ := .sort .one) rfl
      simp only [List.map_nil, preludeSemEnv, eval]
      exact ⟨uAt_nat_mem T hk, T.uAt_good 1⟩
    -- 9. Nat.rec
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | _⟩ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ :=
        .forallE (.forallE (.const "Nat" []) (.sort u))
          (.forallE (.app (.bvar 0) (.const "Nat.zero" []))
            (.forallE (.forallE (.const "Nat" [])
              (.forallE (.app (.bvar 2) (.bvar 0))
                (.app (.bvar 3) (.app (.const "Nat.succ" []) (.bvar 1)))))
              (.forallE (.const "Nat" [])
                (.app (.bvar 3) (.bvar 0)))))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, zNatRecFn, eval,
        List.getD_cons_zero, List.getD_cons_succ]
      apply zLam_sound T; intro m hm
      apply zLam_sound T; intro z hz
      have hCongr :
          zPi natSet (fun n => zPi (zApp m n) (fun _ => zApp m (pair one n))) =
          zPi natSet (fun n => zPi (zApp m n) (fun _ => zApp m (zApp zNatSuccFn n))) := by
        apply zPi_congr rfl; intro n hn
        apply zPi_congr rfl; intro _ _
        rw [zNatSuccFn_app hn]
      rw [← hCongr]
      apply zLam_sound T; intro s hs
      apply zLam_sound T; intro t ht
      obtain ⟨n, rfl⟩ := mem_natSet.mp ht
      rw [zNatRecVal_code]
      exact ⟨zNatRec_mem T hm hz hs n, T.uAt_elem_good _ (zApp_mem hm ht)⟩
    -- 10. Nat.zero
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | _ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ := .const "Nat" []) rfl
      simp only [List.map_nil, preludeSemEnv, eval]
      exact ⟨mem_natSet.mpr ⟨0, rfl⟩, .natSet⟩
    -- 11. Nat.succ
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | _ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ := .forallE (.const "Nat" []) (.const "Nat" [])) rfl
      simp only [List.map_nil, preludeSemEnv, zNatSuccFn, eval]
      apply zLam_sound T; intro n hn
      obtain ⟨m, rfl⟩ := mem_natSet.mp hn
      exact ⟨mem_natSet.mpr ⟨m + 1, rfl⟩, .natSet⟩
    -- 12. Nonempty
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | _⟩ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ := .forallE (.sort u) .prop) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, zNonemptyFn, eval, VLevel.eval, T.uAt_zero]
      apply zLam_sound T; intro α _
      exact ⟨zNonemptyVal_mem_propSet α, .propSet⟩
    -- 13. Nonempty.rec
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | _⟩ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ :=
        .forallE (.sort u)
          (.forallE (.forallE (.app (.const "Nonempty" [u]) (.bvar 0)) .prop)
            (.forallE (.forallE (.bvar 1)
              (.app (.bvar 1) (.app (.app (.const "Nonempty.intro" [u]) (.bvar 2)) (.bvar 0))))
              (.forallE (.app (.const "Nonempty" [u]) (.bvar 2))
                (.app (.bvar 2) (.bvar 0)))))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, eval, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, T.uAt_zero]
      apply one_sound T
      rw [zPi_eq_trueSet_iff]; intro α hα
      rw [zNonemptyFn_app hα]
      rw [zPi_eq_trueSet_iff]; intro m hm
      rw [zPi_eq_trueSet_iff]; intro minor hminor
      rw [zPi_eq_trueSet_iff]; intro t ht
      have hEx : ∃ x, x ∈ᶻ α := by
        unfold zNonemptyVal at ht
        by_cases hex : ∃ x, x ∈ᶻ α
        · exact hex
        · rw [ite_eq_right hex] at ht; exact False.elim (not_mem_empty _ ht)
      obtain ⟨x, hx⟩ := hEx
      have ht1 : t = one := by
        unfold zNonemptyVal at ht
        rw [ite_eq_left ⟨x, hx⟩, trueSet, mem_singleton] at ht; exact ht
      have hApp := zApp_mem hminor hx
      have hOne : zApp (zApp one α) x = one := by
        unfold zApp; rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [hOne] at hApp
      rw [ht1]
      exact mem_propSet_of_inhabited (zApp_mem hm (ht1 ▸ ht)) hApp
    -- 14. Nonempty.intro
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | _⟩ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ :=
        .forallE (.sort u) (.forallE (.bvar 0) (.app (.const "Nonempty" [u]) (.bvar 1)))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, eval,
        List.getD_cons_zero, List.getD_cons_succ]
      apply one_sound T
      rw [zPi_eq_trueSet_iff]; intro α hα
      rw [zPi_eq_trueSet_iff]; intro x hx
      rw [zNonemptyFn_app hα]
      unfold zNonemptyVal; rw [ite_eq_left ⟨x, hx⟩]
    -- 15. Eq
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | _⟩ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ :=
        .forallE (.sort u) (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, zEqFn, eval, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, T.uAt_zero]
      apply zLam_sound T; intro α _
      apply zLam_sound T; intro a _
      apply zLam_sound T; intro b _
      exact ⟨zEqVal_mem_propSet a b, .propSet⟩
    -- 16. Eq.rec
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨uRec, _ | ⟨u, _ | _⟩⟩ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ :=
        .forallE (.sort u)
          (.forallE (.bvar 0)
            (.forallE (.forallE (.bvar 1)
              (.forallE (.app (.app (.app (.const "Eq" [u]) (.bvar 2)) (.bvar 1)) (.bvar 0))
                (.sort uRec)))
              (.forallE (.app (.app (.bvar 0) (.bvar 1))
                (.app (.app (.const "Eq.refl" [u]) (.bvar 2)) (.bvar 1)))
                (.forallE (.bvar 3)
                  (.forallE (.app (.app (.app (.const "Eq" [u]) (.bvar 4)) (.bvar 3)) (.bvar 0))
                    (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, zEqRecFn, eval,
        List.getD_cons_zero, List.getD_cons_succ]
      apply zLam_sound T; intro α hα
      apply zLam_sound T; intro a ha
      have hMotCongr :
          zPi α (fun b => zPi (zEqVal a b) (fun _ => T.uAt (uRec.eval val))) =
          zPi α (fun b => zPi (zApp (zApp (zApp (zEqFn (T.uAt (u.eval val))) α) a) b) (fun _ => T.uAt (uRec.eval val))) := by
        apply zPi_congr rfl; intro b hb
        rw [zEqFn_app hα ha hb]
      rw [← hMotCongr]
      apply zLam_sound T; intro m hm
      have hOneRefl : zApp (zApp one α) a = one := by
        unfold zApp; rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [hOneRefl]
      apply zLam_sound T; intro minor hminor
      apply zLam_sound T; intro b hb
      rw [zEqFn_app hα ha hb]
      apply zLam_sound T; intro h hh
      have ⟨hab, hh1⟩ := zEqVal_eq_trueSet_of_mem hh
      subst hab; subst hh1
      have hMa := zApp_mem hm ha
      have hMah := zApp_mem hMa hh
      exact ⟨hminor, T.uAt_elem_good _ hMah⟩
    -- 17. Eq.refl
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨u, _ | _⟩ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ :=
        .forallE (.sort u) (.forallE (.bvar 0)
          (.app (.app (.app (.const "Eq" [u]) (.bvar 1)) (.bvar 0)) (.bvar 0)))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, eval,
        List.getD_cons_zero, List.getD_cons_succ]
      apply one_sound T
      rw [zPi_eq_trueSet_iff]; intro α hα
      rw [zPi_eq_trueSet_iff]; intro a ha
      rw [zEqFn_app hα ha ha]
      unfold zEqVal; rw [ite_eq_left rfl]
    -- 18. Iff
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | _ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ := .forallE .prop (.forallE .prop .prop)) rfl
      simp only [List.map_nil, preludeSemEnv, zIffFn, eval, VLevel.eval, T.uAt_zero]
      apply zLam_sound T; intro a _
      apply zLam_sound T; intro b _
      exact ⟨zIffVal_mem_propSet a b, .propSet⟩
    -- 19. Iff.rec
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨uRec, _ | _⟩ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ :=
        .forallE .prop
          (.forallE .prop
            (.forallE (.forallE (.app (.app (.const "Iff" []) (.bvar 1)) (.bvar 0)) (.sort uRec))
              (.forallE (.forallE (.forallE (.bvar 2) (.bvar 2))
                (.forallE (.forallE (.bvar 2) (.bvar 4))
                  (.app (.bvar 2)
                    (.app (.app (.app (.app (.const "Iff.intro" []) (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0)))))
                (.forallE (.app (.app (.const "Iff" []) (.bvar 3)) (.bvar 2))
                  (.app (.bvar 2) (.bvar 0))))))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, zIffRecFn, eval, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, T.uAt_zero]
      apply zLam_sound T; intro a ha
      apply zLam_sound T; intro b hb
      rw [zIffFn_app ha hb]
      apply zLam_sound T; intro m hm
      have hOneIntro : ∀ mp mpr : ZFSet.{u}, zApp (zApp (zApp (zApp one a) b) mp) mpr = one := by
        intro mp mpr; unfold zApp; simp
      have hMinCongr :
          zPi (zPi a fun _ => b) (fun _ => zPi (zPi b fun _ => a) (fun _ => zApp m one)) =
          zPi (zPi a fun _ => b) (fun mp => zPi (zPi b fun _ => a) (fun mpr =>
            zApp m (zApp (zApp (zApp (zApp one a) b) mp) mpr))) := by
        apply zPi_congr rfl; intro mp _
        apply zPi_congr rfl; intro mpr _
        rw [hOneIntro]
      rw [← hMinCongr]
      apply zLam_sound T; intro minor hminor
      apply zLam_sound T; intro t ht
      have ⟨hab, ht1⟩ := zIffVal_eq_trueSet_of_mem ht
      subst hab; subst ht1
      have hSelf : one ∈ᶻ zPi a (fun _ => a) := by rw [zPi_prop_self ha]; exact one_mem_trueSet
      have hM1 := zApp_mem hminor hSelf
      have hM2 := zApp_mem hM1 hSelf
      exact ⟨hM2, T.uAt_elem_good _ (zApp_mem hm ht)⟩
    -- 20. Iff.intro
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | _ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ :=
        .forallE .prop (.forallE .prop
          (.forallE (.forallE (.bvar 1) (.bvar 1))
            (.forallE (.forallE (.bvar 1) (.bvar 3))
              (.app (.app (.const "Iff" []) (.bvar 3)) (.bvar 2)))))) rfl
      simp only [List.map_nil, preludeSemEnv, eval, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, T.uAt_zero]
      apply one_sound T
      rw [zPi_eq_trueSet_iff]; intro a ha
      rw [zPi_eq_trueSet_iff]; intro b hb
      rw [zPi_eq_trueSet_iff]; intro mp hmp
      rw [zPi_eq_trueSet_iff]; intro mpr hmpr
      rw [zIffFn_app ha hb]
      have hab : a = b := by
        rw [propSet, mem_upair] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · have h := zApp_mem hmpr one_mem_trueSet; exact False.elim (not_mem_empty _ h)
        · have h := zApp_mem hmp one_mem_trueSet; exact False.elim (not_mem_empty _ h)
        · rfl
      unfold zIffVal; rw [ite_eq_left hab]
    -- 21. False
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | _ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ := .prop) rfl
      simp only [List.map_nil, preludeSemEnv, eval, VLevel.eval, T.uAt_zero]
      exact ⟨by rw [propSet, mem_upair]; exact Or.inl rfl, .propSet⟩
    -- 22. False.rec
    · have hEq : info = _ := Option.some.inj hLk.symm; subst hEq
      rcases args with _ | ⟨uRec, _ | _⟩ <;> try (cases hLen; done)
      apply goal_of_eq T (e₂ :=
        .forallE (.forallE (.const "False" []) (.sort uRec))
          (.forallE (.const "False" []) (.app (.bvar 1) (.bvar 0)))) rfl
      simp only [List.map_cons, List.map_nil, preludeSemEnv, eval,
        List.getD_cons_zero, List.getD_cons_succ]
      apply one_sound T
      rw [zPi_eq_trueSet_iff]; intro _ _
      rw [zPi_eq_trueSet_iff]; intro t ht
      exact False.elim (not_mem_empty _ ht)

/-! ### Context Satisfaction, Application-Spine Invariant (`SubExprSound`), and Main Soundness -/

/-- A valuation `ρ : List ZFSet.{u}` satisfies a typing context `ctx`. -/
inductive CtxSat.{u} {k : Nat} (T : FinUnivTower.{u} k) (senv : SemEnv.{u})
    (val : String → Nat) : Context → List ZFSet.{u} → Prop where
  | nil : CtxSat T senv val [] []
  | cdecl {ctx ρ A x} :
      CtxSat T senv val ctx ρ →
      x ∈ᶻ eval T senv val ρ A →
      GoodSet T.U (eval T senv val ρ A) →
      CtxSat T senv val (.cdecl A :: ctx) (x :: ρ)
  | ldef {ctx ρ A v} :
      CtxSat T senv val ctx ρ →
      eval T senv val ρ v ∈ᶻ eval T senv val ρ A →
      GoodSet T.U (eval T senv val ρ A) →
      CtxSat T senv val (.ldef A v :: ctx) (eval T senv val ρ v :: ρ)

private theorem ctxSat_lookupType.{u} {k : Nat} {T : FinUnivTower.{u} k} {senv : SemEnv.{u}}
    {val : String → Nat} {ctx ρ i ty}
    (hSat : CtxSat T senv val ctx ρ) (hLk : ctx.lookupType i = some ty) :
    ρ.getD i empty ∈ᶻ eval T senv val ρ ty ∧ GoodSet T.U (eval T senv val ρ ty) := by
  induction hSat generalizing i ty with
  | nil => simp [Context.lookupType] at hLk
  | @cdecl ctx ρ A x hSat hMem hG ih =>
      cases i with
      | zero =>
          simp only [Context.lookupType, Option.some.injEq] at hLk
          subst hLk; rw [eval_lift]; exact ⟨hMem, hG⟩
      | succ i =>
          simp only [Context.lookupType, Option.map_eq_some_iff] at hLk
          obtain ⟨ty', hLk', rfl⟩ := hLk
          rw [eval_lift]; exact ih hLk'
  | @ldef ctx ρ A v hSat hMem hG ih =>
      cases i with
      | zero =>
          simp only [Context.lookupType, Option.some.injEq] at hLk
          subst hLk; rw [eval_lift]; exact ⟨hMem, hG⟩
      | succ i =>
          simp only [Context.lookupType, Option.map_eq_some_iff] at hLk
          obtain ⟨ty', hLk', rfl⟩ := hLk
          rw [eval_lift]; exact ih hLk'

private theorem ctxSat_lookupVal.{u} {k : Nat} {T : FinUnivTower.{u} k} {senv : SemEnv.{u}}
    {val : String → Nat} {ctx ρ i v}
    (hSat : CtxSat T senv val ctx ρ) (hLk : ctx.lookupVal i = some v) :
    eval T senv val ρ v = ρ.getD i empty := by
  induction hSat generalizing i v with
  | nil => simp [Context.lookupVal] at hLk
  | @cdecl ctx ρ A x hSat _ _ ih =>
      cases i with
      | zero => simp [Context.lookupVal, LocalDecl.value?] at hLk
      | succ i =>
          simp only [Context.lookupVal, Option.map_eq_some_iff] at hLk
          obtain ⟨val', hLk', rfl⟩ := hLk
          rw [eval_lift]; exact ih hLk'
  | @ldef ctx ρ A v hSat _ _ ih =>
      cases i with
      | zero =>
          simp only [Context.lookupVal, LocalDecl.value?, Option.map_some, Option.some.injEq] at hLk
          subst hLk; rw [eval_lift]; rfl
      | succ i =>
          simp only [Context.lookupVal, Option.map_eq_some_iff] at hLk
          obtain ⟨val', hLk', rfl⟩ := hLk
          rw [eval_lift]; exact ih hLk'

/-- Strengthened soundness invariant for `HasType`: preserves semantic membership & `GoodSet`
    recursively down every application spine `.app f a`, enabling clean semantic inversion
    in `IsDefEq.quot_red` and `IsDefEq.iota`! -/
def SubExprSound.{u} {k : Nat} (T : FinUnivTower.{u} k) (senv : SemEnv.{u})
    (val : String → Nat) (ρ : List ZFSet.{u}) : VExpr → ZFSet.{u} → Prop
  | .app f a, ty =>
      eval T senv val ρ (.app f a) ∈ᶻ ty ∧ GoodSet T.U ty ∧
      ∃ A B,
        SubExprSound T senv val ρ f (zPi A B) ∧
        SubExprSound T senv val ρ a A ∧
        B (eval T senv val ρ a) = ty
  | e, ty =>
      eval T senv val ρ e ∈ᶻ ty ∧ GoodSet T.U ty

theorem SubExprSound.mem.{u} {k : Nat} {T : FinUnivTower.{u} k} {senv : SemEnv.{u}}
    {val : String → Nat} {ρ : List ZFSet.{u}} {e : VExpr} {ty : ZFSet.{u}}
    (h : SubExprSound T senv val ρ e ty) : eval T senv val ρ e ∈ᶻ ty := by
  cases e <;> exact h.1

theorem SubExprSound.good.{u} {k : Nat} {T : FinUnivTower.{u} k} {senv : SemEnv.{u}}
    {val : String → Nat} {ρ : List ZFSet.{u}} {e : VExpr} {ty : ZFSet.{u}}
    (h : SubExprSound T senv val ρ e ty) : GoodSet T.U ty := by
  cases e <;> first | exact h.2.1 | exact h.2

/-- Walk one step UP a non-`trueSet` application spine. -/
theorem spine_up.{u} {k : Nat} {T : FinUnivTower.{u} k} {senv : SemEnv.{u}}
    {val : String → Nat} {ρ : List ZFSet.{u}} {f a : VExpr} {ty : ZFSet.{u}}
    (hSub : SubExprSound T senv val ρ (.app f a) ty) (hNe : ty ≠ trueSet) :
    ∃ A B, SubExprSound T senv val ρ f (zPi A B) ∧ SubExprSound T senv val ρ a A ∧
      B (eval T senv val ρ a) = ty ∧ zPi A B ≠ trueSet := by
  obtain ⟨_, _, A, B, hf, ha, hBa⟩ := hSub
  refine ⟨A, B, hf, ha, hBa, fun hEq => hNe ?_⟩
  rw [← hBa]
  exact zPi_eq_trueSet_iff.mp hEq _ ha.mem

/-- Walk one step DOWN a non-`trueSet` application spine using `rawPi` domain uniqueness! -/
theorem spine_arg_mem.{u} {k : Nat} {T : FinUnivTower.{u} k} {senv : SemEnv.{u}}
    {val : String → Nat} {ρ : List ZFSet.{u}}
    {f a : VExpr} {ty A' : ZFSet.{u}} {B' : ZFSet.{u} → ZFSet.{u}}
    (hSub : SubExprSound T senv val ρ (.app f a) ty) (hNe : ty ≠ trueSet)
    (hf' : eval T senv val ρ f ∈ᶻ zPi A' B') :
    eval T senv val ρ a ∈ᶻ A' ∧ eval T senv val ρ (.app f a) ∈ᶻ B' (eval T senv val ρ a) := by
  obtain ⟨_, _, A, B, hfSub, haSub, hBa⟩ := hSub
  have ha : eval T senv val ρ a ∈ᶻ A := haSub.mem
  have hf : eval T senv val ρ f ∈ᶻ zPi A B := hfSub.mem
  have hPiNe : ¬ ∀ x, x ∈ᶻ A → B x = trueSet := fun hall => hNe (hBa ▸ hall _ ha)
  have hfRaw : eval T senv val ρ f ∈ᶻ rawPi A B := zPi_eq_rawPi hPiNe ▸ hf
  have hfNeOne : eval T senv val ρ f ≠ one := fun h => one_not_mem_rawPi _ _ (h ▸ hfRaw)
  have hPiNe' : ¬ ∀ x, x ∈ᶻ A' → B' x = trueSet := by
    intro hall
    rw [zPi_eq_trueSet_iff.mpr hall, trueSet, mem_singleton] at hf'
    exact hfNeOne hf'
  have hfRaw' : eval T senv val ρ f ∈ᶻ rawPi A' B' := zPi_eq_rawPi hPiNe' ▸ hf'
  have hDomEq : A = A' := rawPi_dom_eq hfRaw hfRaw'
  have ha' : eval T senv val ρ a ∈ᶻ A' := hDomEq ▸ ha
  exact ⟨ha', zApp_mem hf' ha'⟩

private theorem listEquiv_map_eval (val : String → Nat) :
    ∀ {ls₁ ls₂ : List VLevel}, VLevel.ListEquiv ls₁ ls₂ →
      ls₁.map (VLevel.eval val) = ls₂.map (VLevel.eval val)
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hs⟩ => by
      simp only [List.map_cons]
      rw [h val, listEquiv_map_eval val hs]

private theorem lookupInductive_findIn_mem {name : String} :
    ∀ {idx : Nat} {ts : List InductiveTypeSpec} {res},
      Env.lookupInductive.findIn name idx ts = some res → name ∈ ts.map (·.name)
  | _, [], _, h => by simp [Env.lookupInductive.findIn] at h
  | idx, t :: ts, res, h => by
      unfold Env.lookupInductive.findIn at h
      by_cases h1 : (t.name == name) = true
      · exact List.mem_cons.mpr (Or.inl (beq_iff_eq.mp h1).symm)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        exact List.mem_cons.mpr (Or.inr (lookupInductive_findIn_mem h))

private theorem lookupInductive_mem_names {env : Env} {name : String} {res}
    (h : env.lookupInductive name = some res) :
    name ∈ env.flatMap (fun | .inductDecl b => b.types.map (·.name) | _ => []) := by
  induction env with
  | nil => simp [Env.lookupInductive] at h
  | cons d rest ih =>
      cases d with
      | inductDecl block =>
          unfold Env.lookupInductive at h
          simp only [List.flatMap_cons, List.mem_append]
          cases hF : Env.lookupInductive.findIn name 0 block.types with
          | some r => exact Or.inl (lookupInductive_findIn_mem hF)
          | none => rw [hF] at h; exact Or.inr (ih h)
      | axiomDecl _ _ _ => exact ih h
      | defnDecl _ _ _ _ => exact ih h
      | opaqueDecl _ _ _ _ => exact ih h
      | quotDecl => exact ih h

private theorem leanPreludeEnv_lookupInductive_cases {name : String}
    {block : MutualInductiveSpec} {tIdx : Nat} {t : InductiveTypeSpec}
    (h : Prelude.leanPreludeEnv.lookupInductive name = some (block, tIdx, t)) :
    (name = "Nat" ∧ block = Prelude.natBlock ∧ tIdx = 0 ∧ t = Prelude.natBlock.types[0]) ∨
    (name = "Nonempty" ∧ block = Prelude.nonemptyBlock ∧ tIdx = 0 ∧ t = Prelude.nonemptyBlock.types[0]) ∨
    (name = "Eq" ∧ block = Prelude.eqBlock ∧ tIdx = 0 ∧ t = Prelude.eqBlock.types[0]) ∨
    (name = "Iff" ∧ block = Prelude.iffBlock ∧ tIdx = 0 ∧ t = Prelude.iffBlock.types[0]) ∨
    (name = "False" ∧ block = Prelude.falseBlock ∧ tIdx = 0 ∧ t = Prelude.falseBlock.types[0]) := by
  have hMem : name ∈ ["Nat", "Nonempty", "Eq", "Iff", "False"] := lookupInductive_mem_names h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl
  · have hEq : some (block, tIdx, t) = some (Prelude.natBlock, 0, Prelude.natBlock.types[0]) :=
      h.symm.trans rfl
    rcases Option.some.inj hEq with ⟨rfl, rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · have hEq : some (block, tIdx, t) = some (Prelude.nonemptyBlock, 0, Prelude.nonemptyBlock.types[0]) :=
      h.symm.trans rfl
    rcases Option.some.inj hEq with ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · have hEq : some (block, tIdx, t) = some (Prelude.eqBlock, 0, Prelude.eqBlock.types[0]) :=
      h.symm.trans rfl
    rcases Option.some.inj hEq with ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  · have hEq : some (block, tIdx, t) = some (Prelude.iffBlock, 0, Prelude.iffBlock.types[0]) :=
      h.symm.trans rfl
    rcases Option.some.inj hEq with ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
  · have hEq : some (block, tIdx, t) = some (Prelude.falseBlock, 0, Prelude.falseBlock.types[0]) :=
      h.symm.trans rfl
    rcases Option.some.inj hEq with ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))

private theorem leanPreludeEnv_lookupStructure_cases {name : String}
    {block : MutualInductiveSpec} {t : InductiveTypeSpec} {c : CtorSpec}
    (h : Prelude.leanPreludeEnv.lookupStructure name = some (block, t, c)) :
    (name = "Iff" ∧ block = Prelude.iffBlock ∧ t = Prelude.iffBlock.types[0] ∧
      c = Prelude.iffBlock.types[0].ctors[0]) ∨
    (name = "Nonempty" ∧ block = Prelude.nonemptyBlock ∧ t = Prelude.nonemptyBlock.types[0] ∧
      c = Prelude.nonemptyBlock.types[0].ctors[0]) := by
  unfold Env.lookupStructure at h
  cases hInd : Prelude.leanPreludeEnv.lookupInductive name with
  | none => rw [hInd] at h; cases h
  | some val =>
      rw [hInd] at h
      rcases val with ⟨b, idx, ts⟩
      rcases leanPreludeEnv_lookupInductive_cases hInd with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · cases h
      · have hEq : some (block, t, c) =
            some (Prelude.nonemptyBlock, Prelude.nonemptyBlock.types[0],
              Prelude.nonemptyBlock.types[0].ctors[0]) := h.symm.trans rfl
        rcases Option.some.inj hEq with ⟨rfl, rfl, rfl⟩
        exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
      · cases h
      · have hEq : some (block, t, c) =
            some (Prelude.iffBlock, Prelude.iffBlock.types[0],
              Prelude.iffBlock.types[0].ctors[0]) := h.symm.trans rfl
        rcases Option.some.inj hEq with ⟨rfl, rfl, rfl⟩
        exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · cases h

/-- **Main Soundness Theorem for any `k`-level Grothendieck Tower (`k ≥ 1`)**:
    In any environment `env` with a sound interpretation `senv` inside `T : FinUnivTower.{u} k`,
    every `HasType (some k)` derivation satisfies `SubExprSound` and every `IsDefEq (some k)`
    derivation denotes the **exact same `ZFSet.{u}`**! -/
theorem soundness_tower.{u} {k : Nat} (T : FinUnivTower.{u} k) (hk : 1 ≤ k)
    {env : Env} {senv : SemEnv.{u}} (hEnv : EnvSound T env senv)
    {lparams : List String} {ctx : Context} {e ty : VExpr}
    (h : HasType (some k) env lparams ctx e ty) :
    ∀ (val : String → Nat) (ρ : List ZFSet.{u}),
      (∀ x, val x < k) → CtxSat T senv val ctx ρ →
      SubExprSound T senv val ρ e (eval T senv val ρ ty) :=
  @HasType.rec (some k) env lparams
    (motive_1 := fun ctx e ty _ => ∀ (val : String → Nat) (ρ : List ZFSet.{u}),
      (∀ x, val x < k) → CtxSat T senv val ctx ρ →
      SubExprSound T senv val ρ e (eval T senv val ρ ty))
    (motive_2 := fun ctx e₁ e₂ ty _ => ∀ (val : String → Nat) (ρ : List ZFSet.{u}),
      (∀ x, val x < k) → CtxSat T senv val ctx ρ →
      eval T senv val ρ e₁ = eval T senv val ρ e₂ ∧
      eval T senv val ρ e₁ ∈ᶻ eval T senv val ρ ty ∧
      GoodSet T.U (eval T senv val ρ ty))
    -- 1. bvar
    (fun hLk val ρ _ hSat => ctxSat_lookupType hSat hLk)
    -- 2. sort
    (fun hu val _ hVal _ => by
      have hlt : _ < k := hu.2 val hVal
      simp only [eval, VLevel.eval]
      exact ⟨T.uAt_mem_succ hlt, T.uAt_good _⟩)
    -- 3. const
    (fun {ctx name args info} hLk hLen hArgs val ρ hVal _ => by
      have hS := hEnv.const_sound name info args lparams val hLk hLen hArgs hVal
      have hClosed := (hEnv.const_closed name info hLk).1
      have hNil : eval T senv val ρ (info.type.instLevels info.lparams args) =
          eval T senv val [] (info.type.instLevels info.lparams args) := by
        rw [eval_instLevels, eval_instLevels]
        exact eval_closed_nil T senv _ hClosed ρ
      simp only [SubExprSound, eval]
      rw [hNil]
      exact ⟨hS.1, hS.2.1⟩)
    -- 4. app
    (fun _ _ ihf iha val ρ hVal hSat => by
      have hf := ihf val ρ hVal hSat
      have ha := iha val ρ hVal hSat
      simp only [SubExprSound, eval] at hf ha ⊢
      rw [eval_inst]
      refine ⟨zApp_mem hf.mem ha.mem, T.goodSet_zPi_fiber hf.good hf.mem ha.mem,
        eval T senv val ρ _, fun x => eval T senv val (x :: ρ) _, hf, ha, rfl⟩)
    -- 5. lam
    (fun _ _ ihA ihb val ρ hVal hSat => by
      have hA := (ihA val ρ hVal hSat).mem
      have hAG := T.uAt_elem_good _ hA
      have hBody : ∀ x, x ∈ᶻ eval T senv val ρ _ →
          eval T senv val (x :: ρ) _ ∈ᶻ eval T senv val (x :: ρ) _ ∧
          GoodSet T.U (eval T senv val (x :: ρ) _) := fun x hx =>
        let h := ihb val (x :: ρ) hVal (.cdecl hSat hx hAG)
        ⟨h.mem, h.good⟩
      simp only [SubExprSound, eval]
      exact zLam_sound T hBody)
    -- 6. forallE
    (fun {ctx A u B v} _ _ ihA ihB val ρ hVal hSat => by
      have hA := (ihA val ρ hVal hSat).mem
      have hAG := T.uAt_elem_good _ hA
      simp only [SubExprSound, eval, VLevel.eval]
      by_cases hv0 : v.eval val = 0
      · simp only [hv0, ↓reduceIte, T.uAt_zero]
        refine ⟨zPi_mem_propSet ?_, .propSet⟩
        intro x hx
        have hBx := (ihB val (x :: ρ) hVal (.cdecl hSat hx hAG)).mem
        simpa [eval, hv0, T.uAt_zero] using hBx
      · simp only [hv0, ↓reduceIte]
        have hA' : eval T senv val ρ A ∈ᶻ T.uAt (Nat.max (u.eval val) (v.eval val)) :=
          uAt_mono T (Nat.le_max_left _ _) hA
        have hB' : ∀ x, x ∈ᶻ eval T senv val ρ A →
            eval T senv val (x :: ρ) B ∈ᶻ T.uAt (Nat.max (u.eval val) (v.eval val)) := by
          intro x hx
          have hBx := (ihB val (x :: ρ) hVal (.cdecl hSat hx hAG)).mem
          exact uAt_mono T (Nat.le_max_right _ _) hBx
        have hMaxPos : Nat.max (u.eval val) (v.eval val) ≠ 0 := by
          intro h0
          have hle : v.eval val ≤ Nat.max (u.eval val) (v.eval val) := Nat.le_max_right _ _
          rw [h0] at hle
          exact hv0 (Nat.eq_zero_of_le_zero hle)
        exact ⟨uAt_zPi_closed_any T hk hMaxPos hA' hB', T.uAt_good _⟩)
    -- 7. letE
    (fun _ _ _ _ ihv ihb val ρ hVal hSat => by
      have hv := ihv val ρ hVal hSat
      have hb := ihb val (eval T senv val ρ _ :: ρ) hVal (.ldef hSat hv.mem hv.good)
      simp only [SubExprSound, eval]
      rw [eval_inst]
      exact ⟨hb.mem, hb.good⟩)
    -- 8. proj
    (fun {ctx structName block t c us params s idx fieldTy projTy}
        hLk hUsLen _ hPLen _ hField hProjTy hElim ihs val ρ hVal hSat => by
      have hStruct : Prelude.leanPreludeEnv.lookupStructure structName = some (block, t, c) := by
        unfold Env.lookupStructure at hLk ⊢
        rw [hEnv.lookup_ind] at hLk; exact hLk
      rcases leanPreludeEnv_lookupStructure_cases hStruct with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rcases us with _ | _ <;> try (cases hUsLen; done)
        rcases params with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (cases hPLen; done)
        have hs := (ihs val ρ hVal hSat).mem
        simp only [VExpr.apps, List.foldl, eval, List.map_nil] at hs
        rw [hEnv.prelude_agree "Iff" (by decide)] at hs
        simp only [preludeSemEnv] at hs
        obtain ⟨ha, hb, hab⟩ := zIffFn_mem_inv hs
        subst hProjTy
        rcases idx with _ | _ | idx'
        · have hF : fieldTy = VExpr.arrow (.bvar 1) (.bvar 0) := by
            have hEq : some (CtorField.nonRec fieldTy) = some (.nonRec (VExpr.arrow (.bvar 1) (.bvar 0))) :=
              hField.symm.trans rfl
            exact CtorField.nonRec.inj (Option.some.inj hEq)
          subst hF
          have hExpr : computeProjType Prelude.iffBlock "Iff" [] [a, b] s 0
              (VExpr.arrow (.bvar 1) (.bvar 0)) = .forallE a b.lift := by
            simp [computeProjType, Prelude.iffBlock, MutualInductiveSpec.single,
              VExpr.instLevels, VExpr.substOuter, VExpr.liftN, VExpr.liftN_zero]
          rw [hExpr]
          simp only [SubExprSound, eval]
          have hPi : zPi (eval T senv val ρ a) (fun x => eval T senv val (x :: ρ) b.lift) = trueSet := by
            rw [zPi_congr rfl (fun x _ => eval_lift T senv val x ρ b), ← hab]
            exact zPi_prop_self ha
          exact one_sound T hPi
        · have hF : fieldTy = VExpr.arrow (.bvar 1) (.bvar 2) := by
            have hEq : some (CtorField.nonRec fieldTy) = some (.nonRec (VExpr.arrow (.bvar 1) (.bvar 2))) :=
              hField.symm.trans rfl
            exact CtorField.nonRec.inj (Option.some.inj hEq)
          subst hF
          have hExpr : computeProjType Prelude.iffBlock "Iff" [] [a, b] s 1
              (VExpr.arrow (.bvar 1) (.bvar 2)) = .forallE b a.lift := by
            simp [computeProjType, Prelude.iffBlock, MutualInductiveSpec.single,
              VExpr.instLevels, VExpr.substOuter, VExpr.liftN, VExpr.liftN_zero]
          rw [hExpr]
          simp only [SubExprSound, eval]
          have hPi : zPi (eval T senv val ρ b) (fun x => eval T senv val (x :: ρ) a.lift) = trueSet := by
            rw [zPi_congr rfl (fun x _ => eval_lift T senv val x ρ a), hab]
            exact zPi_prop_self hb
          exact one_sound T hPi
        · simp [Prelude.iffBlock, MutualInductiveSpec.single] at hField
      · rcases hElim with hPos | hElimTrue
        · exact False.elim (Nat.not_lt_zero 0 (hPos (fun _ => 0)))
        · simp [Prelude.nonemptyBlock, MutualInductiveSpec.single] at hElimTrue)
    -- 9. proj_prop
    (fun {ctx structName block t c us params s idx fieldTy projTy}
        hLk hUsLen _ hPLen _ hField hProjTy _ ihs ihProj val ρ hVal hSat => by
      have hStruct : Prelude.leanPreludeEnv.lookupStructure structName = some (block, t, c) := by
        unfold Env.lookupStructure at hLk ⊢
        rw [hEnv.lookup_ind] at hLk; exact hLk
      rcases leanPreludeEnv_lookupStructure_cases hStruct with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rcases us with _ | _ <;> try (cases hUsLen; done)
        rcases params with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (cases hPLen; done)
        have hs := (ihs val ρ hVal hSat).mem
        simp only [VExpr.apps, List.foldl, eval, List.map_nil] at hs
        rw [hEnv.prelude_agree "Iff" (by decide)] at hs
        simp only [preludeSemEnv] at hs
        obtain ⟨ha, hb, hab⟩ := zIffFn_mem_inv hs
        subst hProjTy
        rcases idx with _ | _ | idx'
        · have hF : fieldTy = VExpr.arrow (.bvar 1) (.bvar 0) := by
            have hEq : some (CtorField.nonRec fieldTy) = some (.nonRec (VExpr.arrow (.bvar 1) (.bvar 0))) :=
              hField.symm.trans rfl
            exact CtorField.nonRec.inj (Option.some.inj hEq)
          subst hF
          have hExpr : computeProjType Prelude.iffBlock "Iff" [] [a, b] s 0
              (VExpr.arrow (.bvar 1) (.bvar 0)) = .forallE a b.lift := by
            simp [computeProjType, Prelude.iffBlock, MutualInductiveSpec.single,
              VExpr.instLevels, VExpr.substOuter, VExpr.liftN, VExpr.liftN_zero]
          rw [hExpr]
          simp only [SubExprSound, eval]
          have hPi : zPi (eval T senv val ρ a) (fun x => eval T senv val (x :: ρ) b.lift) = trueSet := by
            rw [zPi_congr rfl (fun x _ => eval_lift T senv val x ρ b), ← hab]
            exact zPi_prop_self ha
          exact one_sound T hPi
        · have hF : fieldTy = VExpr.arrow (.bvar 1) (.bvar 2) := by
            have hEq : some (CtorField.nonRec fieldTy) = some (.nonRec (VExpr.arrow (.bvar 1) (.bvar 2))) :=
              hField.symm.trans rfl
            exact CtorField.nonRec.inj (Option.some.inj hEq)
          subst hF
          have hExpr : computeProjType Prelude.iffBlock "Iff" [] [a, b] s 1
              (VExpr.arrow (.bvar 1) (.bvar 2)) = .forallE b a.lift := by
            simp [computeProjType, Prelude.iffBlock, MutualInductiveSpec.single,
              VExpr.instLevels, VExpr.substOuter, VExpr.liftN, VExpr.liftN_zero]
          rw [hExpr]
          simp only [SubExprSound, eval]
          have hPi : zPi (eval T senv val ρ b) (fun x => eval T senv val (x :: ρ) a.lift) = trueSet := by
            rw [zPi_congr rfl (fun x _ => eval_lift T senv val x ρ a), hab]
            exact zPi_prop_self hb
          exact one_sound T hPi
        · simp [Prelude.iffBlock, MutualInductiveSpec.single] at hField
      · rcases us with _ | ⟨u, _ | _⟩ <;> try (cases hUsLen; done)
        rcases params with _ | ⟨α, _ | _⟩ <;> try (cases hPLen; done)
        rcases idx with _ | idx'
        · have hF : fieldTy = .bvar 0 := by
            have hEq : some (CtorField.nonRec fieldTy) = some (.nonRec (.bvar 0)) :=
              hField.symm.trans rfl
            exact CtorField.nonRec.inj (Option.some.inj hEq)
          subst hF
          have hExpr : computeProjType Prelude.nonemptyBlock "Nonempty" [u] [α] s 0 (.bvar 0) = α := by
            simp [computeProjType, VExpr.instLevels, VExpr.substOuter, VExpr.liftN_zero]
          rw [hProjTy, hExpr]
          have hs := (ihs val ρ hVal hSat).mem
          simp only [VExpr.apps, List.foldl, eval, List.map_cons, List.map_nil] at hs
          rw [hEnv.prelude_agree "Nonempty" (by decide)] at hs
          simp only [preludeSemEnv] at hs
          have hF : falseSet ∈ᶻ T.uAt (u.eval val) := by
            unfold FinUnivTower.uAt; split <;> exact T.falseSet_mem _
          obtain ⟨_, ⟨x, hx⟩⟩ := zNonemptyFn_mem_inv hF hs
          have hProp := (ihProj val ρ hVal hSat).mem
          rw [hProjTy, hExpr] at hProp
          simp only [eval, VLevel.eval, T.uAt_zero] at hProp
          have hTrue : eval T senv val ρ α = trueSet := mem_propSet_of_inhabited hProp hx
          simp only [SubExprSound, eval]
          exact one_sound T hTrue
        · simp [Prelude.nonemptyBlock, MutualInductiveSpec.single] at hField)
    -- 10. natLit
    (fun _ _ val _ _ _ => by
      simp only [SubExprSound, eval, List.map_nil]
      rw [hEnv.prelude_agree "Nat" (by decide)]
      simp only [preludeSemEnv]
      exact ⟨mem_natSet.mpr ⟨_, rfl⟩, .natSet⟩)
    -- 10b. strLit
    (fun {ctx s} _ ih val ρ hVal hSat => by
      have hS := ih val ρ hVal hSat
      have hMem := hS.mem
      rw [eval_expandStrLit] at hMem
      exact ⟨hMem, hS.good⟩)
    -- 11. conv
    (fun _ _ ihe ihEq val ρ hVal hSat => by
      obtain ⟨hEq, _, _⟩ := ihEq val ρ hVal hSat
      rw [← hEq]
      exact ihe val ρ hVal hSat)
    -- 12. IsDefEq.refl
    (fun _ ih val ρ hVal hSat =>
      let h := ih val ρ hVal hSat
      ⟨rfl, h.mem, h.good⟩)
    -- 13. IsDefEq.symm
    (fun _ ih val ρ hVal hSat =>
      let ⟨heq, h1, h2⟩ := ih val ρ hVal hSat
      ⟨heq.symm, heq ▸ h1, h2⟩)
    -- 14. IsDefEq.trans
    (fun _ _ ih1 ih2 val ρ hVal hSat =>
      let ⟨heq1, h1, h2⟩ := ih1 val ρ hVal hSat
      let ⟨heq2, _, _⟩ := ih2 val ρ hVal hSat
      ⟨heq1.trans heq2, h1, h2⟩)
    -- 15. IsDefEq.conv
    (fun _ _ ih1 ih2 val ρ hVal hSat =>
      let ⟨heq, h1, _⟩ := ih1 val ρ hVal hSat
      let ⟨hAB, hA, _⟩ := ih2 val ρ hVal hSat
      ⟨heq, hAB ▸ h1, T.uAt_elem_good _ (hAB ▸ hA)⟩)
    -- 16. IsDefEq.sort_congr
    (fun hu₁ _ heq val _ hVal _ => by
      have hlt : _ < k := hu₁.2 val hVal
      simp only [eval, VLevel.eval, heq val]
      exact ⟨trivial, T.uAt_mem_succ (by rw [← heq val]; exact hlt), T.uAt_good _⟩)
    -- 17. IsDefEq.const_congr
    (fun {ctx name ls₁ ls₂ info} hLk hLen1 _ hArgs1 _ hEq val ρ hVal _ => by
      have hS := hEnv.const_sound name info ls₁ lparams val hLk hLen1 hArgs1 hVal
      have hClosed := (hEnv.const_closed name info hLk).1
      have hMap := listEquiv_map_eval val hEq
      have hNil : eval T senv val ρ (info.type.instLevels info.lparams ls₁) =
          eval T senv val [] (info.type.instLevels info.lparams ls₁) := by
        rw [eval_instLevels, eval_instLevels]
        exact eval_closed_nil T senv _ hClosed ρ
      simp only [eval]
      rw [hNil]
      exact ⟨by rw [hMap], hS.1, hS.2.1⟩)
    -- 18. IsDefEq.app_congr
    (fun _ _ ihf iha val ρ hVal hSat => by
      obtain ⟨heqf, hf, hG⟩ := ihf val ρ hVal hSat
      obtain ⟨heqa, ha, _⟩ := iha val ρ hVal hSat
      simp only [eval] at hf hG ⊢
      rw [eval_inst]
      exact ⟨by rw [heqf, heqa], zApp_mem hf ha, T.goodSet_zPi_fiber hG hf ha⟩)
    -- 19. IsDefEq.lam_congr
    (fun _ _ ihA ihb val ρ hVal hSat => by
      obtain ⟨hAeq, hA, _⟩ := ihA val ρ hVal hSat
      have hAG := T.uAt_elem_good _ hA
      have hb : ∀ x, x ∈ᶻ eval T senv val ρ _ →
          eval T senv val (x :: ρ) _ = eval T senv val (x :: ρ) _ ∧
          eval T senv val (x :: ρ) _ ∈ᶻ eval T senv val (x :: ρ) _ ∧
          GoodSet T.U (eval T senv val (x :: ρ) _) :=
        fun x hx => ihb val (x :: ρ) hVal (.cdecl hSat hx hAG)
      simp only [eval]
      have hS := zLam_sound T (fun x hx => ⟨(hb x hx).2.1, (hb x hx).2.2⟩)
      exact ⟨zLam_congr hAeq fun x hx => (hb x hx).1, hS.1, hS.2⟩)
    -- 20. IsDefEq.forall_congr
    (fun {ctx A₁ A₂ u B₁ B₂ v} _ _ ihA ihB val ρ hVal hSat => by
      obtain ⟨hAeq, hA, _⟩ := ihA val ρ hVal hSat
      have hAG := T.uAt_elem_good _ hA
      have hBeq : ∀ x, x ∈ᶻ eval T senv val ρ A₁ →
          eval T senv val (x :: ρ) B₁ = eval T senv val (x :: ρ) B₂ :=
        fun x hx => (ihB val (x :: ρ) hVal (.cdecl hSat hx hAG)).1
      refine ⟨zPi_congr hAeq hBeq, ?_⟩
      simp only [eval, VLevel.eval]
      by_cases hv0 : v.eval val = 0
      · simp only [hv0, ↓reduceIte, T.uAt_zero]
        refine ⟨zPi_mem_propSet ?_, .propSet⟩
        intro x hx
        have hBx := (ihB val (x :: ρ) hVal (.cdecl hSat hx hAG)).2.1
        simpa [eval, hv0, T.uAt_zero] using hBx
      · simp only [hv0, ↓reduceIte]
        have hA' : eval T senv val ρ A₁ ∈ᶻ T.uAt (Nat.max (u.eval val) (v.eval val)) :=
          uAt_mono T (Nat.le_max_left _ _) hA
        have hB' : ∀ x, x ∈ᶻ eval T senv val ρ A₁ →
            eval T senv val (x :: ρ) B₁ ∈ᶻ T.uAt (Nat.max (u.eval val) (v.eval val)) := by
          intro x hx
          have hBx := (ihB val (x :: ρ) hVal (.cdecl hSat hx hAG)).2.1
          exact uAt_mono T (Nat.le_max_right _ _) hBx
        have hMaxPos : Nat.max (u.eval val) (v.eval val) ≠ 0 := by
          intro h0
          have hle : v.eval val ≤ Nat.max (u.eval val) (v.eval val) := Nat.le_max_right _ _
          rw [h0] at hle
          exact hv0 (Nat.eq_zero_of_le_zero hle)
        exact ⟨uAt_zPi_closed_any T hk hMaxPos hA' hB', T.uAt_good _⟩)
    -- 21. IsDefEq.let_congr
    (fun _ _ _ _ ihv ihb val ρ hVal hSat => by
      obtain ⟨hveq, hv, hAG⟩ := ihv val ρ hVal hSat
      obtain ⟨hbeq, hb, hBG⟩ := ihb val (eval T senv val ρ _ :: ρ) hVal (.ldef hSat hv hAG)
      rw [eval_inst]
      simp only [eval]
      rw [← hveq]
      exact ⟨hbeq, hb, hBG⟩)
    -- 22. IsDefEq.proj_congr
    (fun _ _ _ _ ih1 _ val ρ hVal hSat =>
      let h := ih1 val ρ hVal hSat
      ⟨rfl, h.mem, h.good⟩)
    -- 23. IsDefEq.beta
    (fun _ _ _ _ ihb iha val ρ hVal hSat => by
      have ha := iha val ρ hVal hSat
      have hb := ihb val (eval T senv val ρ _ :: ρ) hVal (.cdecl hSat ha.mem ha.good)
      rw [eval_inst, eval_inst]
      simp only [eval]
      rw [zApp_zLam ha.mem]
      exact ⟨rfl, hb.mem, hb.good⟩)
    -- 24. IsDefEq.zeta
    (fun _ _ _ _ ihv ihb val ρ hVal hSat => by
      have hv := ihv val ρ hVal hSat
      have hb := ihb val (eval T senv val ρ _ :: ρ) hVal (.ldef hSat hv.mem hv.good)
      rw [eval_inst, eval_inst]
      exact ⟨rfl, hb.mem, hb.good⟩)
    -- 25. IsDefEq.ldelta
    (fun hTy hValLk val ρ _ hSat =>
      let ⟨hm, hG⟩ := ctxSat_lookupType hSat hTy
      ⟨(ctxSat_lookupVal hSat hValLk).symm, hm, hG⟩)
    -- 26. IsDefEq.delta
    (fun {ctx name args info body} hLk hValBody hLen hArgs val ρ hVal _ => by
      have hS := hEnv.const_sound name info args lparams val hLk hLen hArgs hVal
      have hClosed := hEnv.const_closed name info hLk
      have hNil1 : eval T senv val ρ (body.instLevels info.lparams args) =
          eval T senv val [] (body.instLevels info.lparams args) := by
        rw [eval_instLevels, eval_instLevels]
        exact eval_closed_nil T senv _ (hClosed.2 body hValBody) ρ
      have hNil2 : eval T senv val ρ (info.type.instLevels info.lparams args) =
          eval T senv val [] (info.type.instLevels info.lparams args) := by
        rw [eval_instLevels, eval_instLevels]
        exact eval_closed_nil T senv _ hClosed.1 ρ
      simp only [eval]
      rw [hNil1, hNil2]
      exact ⟨hS.2.2 body hValBody, hS.1, hS.2.1⟩)
    -- 27. IsDefEq.eta
    (fun {ctx f A B} _ ihf val ρ hVal hSat => by
      have hfSub := ihf val ρ hVal hSat
      have hf := hfSub.mem
      have hG := hfSub.good
      simp only [eval, List.getD_cons_zero] at hf hG ⊢
      refine ⟨?_, hf, hG⟩
      have hFun : (fun x => zApp (eval T senv val (x :: ρ) f.lift) x) = zApp (eval T senv val ρ f) := by
        funext x; rw [eval_lift]
      rw [hFun]
      exact (zLam_zApp (fun x hx => T.goodSet_isSemType (T.goodSet_zPi_fiber hG hf hx)) hf).symm)
    -- 28. IsDefEq.proof_irrel
    (fun _ _ _ ihP ih1 ih2 val ρ hVal hSat => by
      have hP := (ihP val ρ hVal hSat).mem
      have h1 := ih1 val ρ hVal hSat
      have h2 := (ih2 val ρ hVal hSat).mem
      simp only [eval, VLevel.eval, T.uAt_zero] at hP
      exact ⟨proof_irrel_sem hP h1.mem h2, h1.mem, h1.good⟩)
    -- 29. IsDefEq.quot_red
    (fun {ctx u v α r β f h a ty} _ hu hv _ _ ihLhs ihRhs val ρ hVal hSat => by
      have hLhs := ihLhs val ρ hVal hSat
      have hRhs := ihRhs val ρ hVal hSat
      refine ⟨?_, hLhs.mem, hLhs.good⟩
      by_cases hTrue : eval T senv val ρ ty = trueSet
      · have h1 := mem_singleton.mp (hTrue ▸ hLhs.mem)
        have h2 := mem_singleton.mp (hTrue ▸ hRhs.mem)
        exact h1.trans h2.symm
      · -- Unpack all 6 arguments along the `Quot.lift` spine!
        simp only [VExpr.apps, List.foldl] at hLhs ⊢
        obtain ⟨_, _, hSub5, _, _, hNe5⟩ := spine_up hLhs hTrue
        obtain ⟨_, _, hSub4, _, _, hNe4⟩ := spine_up hSub5 hNe5
        obtain ⟨_, _, hSub3, _, _, hNe3⟩ := spine_up hSub4 hNe4
        obtain ⟨_, _, hSub2, _, _, hNe2⟩ := spine_up hSub3 hNe3
        obtain ⟨_, _, hSub1, _, _, hNe1⟩ := spine_up hSub2 hNe2
        have hHeadEq : eval T senv val ρ (.const "Quot.lift" [u, v]) =
            zQuotLiftFn (T.uAt (u.eval val)) (T.uAt (v.eval val)) := by
          simp only [eval, List.map_cons, List.map_nil]
          rw [hEnv.prelude_agree "Quot.lift" (by decide)]; rfl
        let liftTy :=
          zPi (T.uAt (u.eval val)) (fun α' =>
            zPi (zPi α' fun _ => zPi α' fun _ => propSet) (fun r' =>
              zPi (T.uAt (v.eval val)) (fun β' =>
                zPi (zPi α' fun _ => β') (fun f' =>
                  zPi (zPi α' fun x => zPi α' fun y =>
                    zPi (zApp (zApp r' x) y) fun _ => zEqVal (zApp f' x) (zApp f' y)) (fun _ =>
                    zPi (zQuot α' r') (fun _ => β'))))))
        have hHeadMem : eval T senv val ρ (.const "Quot.lift" [u, v]) ∈ᶻ liftTy := by
          rw [hHeadEq]; unfold zQuotLiftFn
          suffices hPair :
              (zLam (T.uAt (u.eval val)) fun α' =>
                zLam (zPi α' fun _ => zPi α' fun _ => propSet) fun r' =>
                  zLam (T.uAt (v.eval val)) fun β' =>
                    zLam (zPi α' fun _ => β') fun f' =>
                      zLam (zPi α' fun x => zPi α' fun y =>
                        zPi (zApp (zApp r' x) y) fun _ => zEqVal (zApp f' x) (zApp f' y)) fun _ =>
                        zLam (zQuot α' r') fun q' => zQuotLift α' r' f' q') ∈ᶻ liftTy ∧
              GoodSet T.U liftTy from hPair.1
          apply zLam_sound T; intro α' _
          apply zLam_sound T; intro r' _
          apply zLam_sound T; intro β' hβ'
          apply zLam_sound T; intro f' hf'
          apply zLam_sound T; intro _ _
          apply zLam_sound T; intro q' hq'
          exact ⟨zQuotLift_mem hf' hq', T.uAt_elem_good _ hβ'⟩
        obtain ⟨hα, hM1⟩ := spine_arg_mem hSub1 hNe1 hHeadMem
        obtain ⟨hr, hM2⟩ := spine_arg_mem hSub2 hNe2 hM1
        obtain ⟨hβ, hM3⟩ := spine_arg_mem hSub3 hNe3 hM2
        obtain ⟨hf, hM4⟩ := spine_arg_mem hSub4 hNe4 hM3
        obtain ⟨hh, hM5⟩ := spine_arg_mem hSub5 hNe5 hM4
        obtain ⟨_, _⟩ := spine_arg_mem hLhs hTrue hM5
        -- Get `eval a ∈ eval α` from `hRhs` (`f a : ty`, `ty ≠ trueSet`)!
        obtain ⟨ha, _⟩ := spine_arg_mem hRhs hTrue hf
        -- Respectfulness of `f` under `r` from `hh`:
        have hRespect : ∀ x y, x ∈ᶻ eval T senv val ρ α → y ∈ᶻ eval T senv val ρ α →
            SemRel (eval T senv val ρ r) x y →
            zApp (eval T senv val ρ f) x = zApp (eval T senv val ρ f) y := by
          intro x y hx hy hSem
          have hRab : zApp (zApp (eval T senv val ρ r) x) y = trueSet :=
            (semRel_iff_zApp hr hx hy).mp hSem
          have h1 := zApp_mem hh hx
          have h2 := zApp_mem h1 hy
          have h3 := zApp_mem h2 (hRab.symm ▸ one_mem_trueSet)
          exact (zEqVal_eq_trueSet_of_mem h3).1
        -- Compute both sides!
        have hMk : eval T senv val ρ (.app (.app (.app (.const "Quot.mk" [u]) α) r) a) =
            zQuotMk (eval T senv val ρ α) (eval T senv val ρ r) (eval T senv val ρ a) := by
          simp only [eval, List.map_cons, List.map_nil]
          rw [hEnv.prelude_agree "Quot.mk" (by decide)]
          simp only [preludeSemEnv]
          exact zQuotMkFn_app hα hr ha
        have hLhsVal :
            eval T senv val ρ
              (.app (.app (.app (.app (.app (.app (.const "Quot.lift" [u, v]) α) r) β) f) h)
                (.app (.app (.app (.const "Quot.mk" [u]) α) r) a)) =
            zQuotLift (eval T senv val ρ α) (eval T senv val ρ r) (eval T senv val ρ f)
              (zQuotMk (eval T senv val ρ α) (eval T senv val ρ r) (eval T senv val ρ a)) := by
          change zApp (zApp (zApp (zApp (zApp (zApp (eval T senv val ρ (.const "Quot.lift" [u, v]))
            (eval T senv val ρ α)) (eval T senv val ρ r)) (eval T senv val ρ β))
            (eval T senv val ρ f)) (eval T senv val ρ h))
            (eval T senv val ρ (.app (.app (.app (.const "Quot.mk" [u]) α) r) a)) = _
          rw [hHeadEq, hMk]; unfold zQuotLiftFn
          rw [zApp_zLam hα, zApp_zLam hr, zApp_zLam hβ, zApp_zLam hf, zApp_zLam hh,
            zApp_zLam (zQuotMk_mem ha)]
        rw [hLhsVal]
        exact zQuotLift_mk ha hRespect)
    -- 30. IsDefEq.iota
    (fun {ctx indName block tIdx t recUs indUs params motives minors idxs
          globalCtorIdx c params' fieldArgs minor lhs rhs ty}
        hLk hRecLen _ hIndUs hPLen hMLen hMinLen hIdxLen hCtor hMinor hPLen' hFLen hLhsEq hRhsEq
        _ _ ihLhs ihRhs val ρ hVal hSat => by
      have hLhs := ihLhs val ρ hVal hSat
      have hRhs := ihRhs val ρ hVal hSat
      refine ⟨?_, hLhs.mem, hLhs.good⟩
      by_cases hTrue : eval T senv val ρ ty = trueSet
      · have h1 : eval T senv val ρ lhs = one := by
          have hm := hLhs.mem; rw [hTrue, trueSet, mem_singleton] at hm; exact hm
        have h2 : eval T senv val ρ rhs = one := by
          have hm := hRhs.mem; rw [hTrue, trueSet, mem_singleton] at hm; exact hm
        exact h1.trans h2.symm
      · rw [hEnv.lookup_ind] at hLk
        rcases leanPreludeEnv_lookupInductive_cases hLk with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        -- Case A: Nat.rec
        · rcases recUs with _ | ⟨uRec, _ | _⟩ <;> try (cases hRecLen; done)
          rcases params with _ | _ <;> try (cases hPLen; done)
          rcases params' with _ | _ <;> try (cases hPLen'; done)
          rcases motives with _ | ⟨m, _ | _⟩ <;> try (cases hMLen; done)
          rcases minors with _ | ⟨z, _ | ⟨s, _ | _⟩⟩ <;> try (cases hMinLen; done)
          rcases idxs with _ | _ <;> try (cases hIdxLen; done)
          subst hIndUs
          have hHeadEq : eval T senv val ρ (.const "Nat.rec" [uRec]) =
              zNatRecFn (T.uAt (uRec.eval val)) := by
            simp only [eval, List.map_cons, List.map_nil]
            rw [hEnv.prelude_agree "Nat.rec" (by decide)]; rfl
          have hHeadMem : eval T senv val ρ (.const "Nat.rec" [uRec]) ∈ᶻ
              zPi (zPi natSet fun _ => T.uAt (uRec.eval val)) (fun m' =>
                zPi (zApp m' (natCode 0)) (fun _ =>
                  zPi (zPi natSet fun n => zPi (zApp m' n) fun _ => zApp m' (pair one n)) (fun _ =>
                    zPi natSet (fun t' => zApp m' t')))) := by
            rw [hHeadEq]; unfold zNatRecFn
            refine (zLam_sound T fun m' hm' => zLam_sound T fun z' hz' =>
              zLam_sound T fun s' hs' => zLam_sound T fun t' ht' => ?_).1
            obtain ⟨n, rfl⟩ := mem_natSet.mp ht'
            rw [zNatRecVal_code]
            exact ⟨zNatRec_mem T hm' hz' hs' n, T.uAt_elem_good _ (zApp_mem hm' ht')⟩
          rcases globalCtorIdx with _ | _ | g'
          -- A1: Nat.zero
          · have hC : c = Prelude.natBlock.types[0].ctors[0] :=
              (Prod.mk.inj (Option.some.inj (hCtor.symm.trans rfl))).2
            subst hC
            have hM : minor = z := Option.some.inj (hMinor.symm.trans rfl)
            subst hM
            rcases fieldArgs with _ | _ <;> try (cases hFLen; done)
            subst hLhsEq; subst hRhsEq
            simp only [VExpr.apps, List.foldl, List.nil_append, List.cons_append,
              InductiveTypeSpec.recName] at hLhs ⊢
            obtain ⟨_, _, hSub3, _, _, hNe3⟩ := spine_up hLhs hTrue
            obtain ⟨_, _, hSub2, _, _, hNe2⟩ := spine_up hSub3 hNe3
            obtain ⟨_, _, hSub1, _, _, hNe1⟩ := spine_up hSub2 hNe2
            obtain ⟨hm, hM1⟩ := spine_arg_mem hSub1 hNe1 hHeadMem
            obtain ⟨hz, hM2⟩ := spine_arg_mem hSub2 hNe2 hM1
            obtain ⟨hs, _⟩ := spine_arg_mem hSub3 hNe3 hM2
            change zApp (zApp (zApp (zApp (senv "Nat.rec" [uRec.eval val]) _) _) _) (senv "Nat.zero" []) = _
            rw [hEnv.prelude_agree "Nat.rec" (by decide), hEnv.prelude_agree "Nat.zero" (by decide)]
            simp only [preludeSemEnv, zNatRecFn]
            rw [zApp_zLam hm, zApp_zLam hz, zApp_zLam hs, zApp_zLam (mem_natSet.mpr ⟨0, rfl⟩),
              zNatRecVal_code]
            rfl
          -- A2: Nat.succ
          · have hC : c = Prelude.natBlock.types[0].ctors[1] :=
              (Prod.mk.inj (Option.some.inj (hCtor.symm.trans rfl))).2
            subst hC
            have hM : s = minor := (Option.some.inj (hMinor.symm.trans rfl)).symm
            rcases hM with rfl
            rcases fieldArgs with _ | ⟨nExpr, _ | _⟩ <;> try (cases hFLen; done)
            subst hLhsEq; subst hRhsEq
            have hLhsRed :
                VExpr.apps (.const Prelude.natBlock.types[0].recName [uRec])
                  ([] ++ [m] ++ [z, s] ++ [] ++
                    [VExpr.apps (.const Prelude.natBlock.types[0].ctors[1].name
                      (if Prelude.natBlock.elimToType = true then [uRec].tail else [uRec])) ([] ++ [nExpr])]) =
                .app (.app (.app (.app (.const "Nat.rec" [uRec]) m) z) s)
                  (.app (.const "Nat.succ" []) nExpr) := rfl
            have hRhsRed :
                VExpr.apps s
                  ([nExpr] ++ buildRecCalls Prelude.natBlock [uRec] [] [m] [z, s]
                    Prelude.natBlock.types[0].ctors[1] [nExpr]) =
                .app (.app s nExpr)
                  (.app (.app (.app (.app (.const "Nat.rec" [uRec]) m) z) s) nExpr) := by
              change VExpr.app (.app s nExpr)
                (.app ((VExpr.app (.app (.app (.const "Nat.rec" [uRec]) m) z) s).liftN 0 0) (nExpr.liftN 0 0)) = _
              rw [VExpr.liftN_zero, VExpr.liftN_zero]
            rw [hLhsRed] at hLhs ⊢
            rw [hRhsRed] at hRhs ⊢
            obtain ⟨_, _, hSub3, _, _, hNe3⟩ := spine_up hLhs hTrue
            obtain ⟨_, _, hSub2, _, _, hNe2⟩ := spine_up hSub3 hNe3
            obtain ⟨_, _, hSub1, _, _, hNe1⟩ := spine_up hSub2 hNe2
            obtain ⟨hm, hM1⟩ := spine_arg_mem hSub1 hNe1 hHeadMem
            obtain ⟨hz, hM2⟩ := spine_arg_mem hSub2 hNe2 hM1
            obtain ⟨hs, _⟩ := spine_arg_mem hSub3 hNe3 hM2
            -- Get `eval nExpr ∈ natSet` from `hRhs = (s nExpr (Nat.rec m z s nExpr))`!
            obtain ⟨_, _, hRhs1, _, _, hRhsNe1⟩ := spine_up hRhs hTrue
            obtain ⟨hn, _⟩ := spine_arg_mem hRhs1 hRhsNe1 hs
            obtain ⟨kNat, hkNat⟩ := mem_natSet.mp hn
            simp only [eval, List.map_cons, List.map_nil]
            rw [hEnv.prelude_agree "Nat.rec" (by decide), hEnv.prelude_agree "Nat.succ" (by decide)]
            simp only [preludeSemEnv, zNatRecFn]
            rw [zApp_zLam hm, zApp_zLam hz, zApp_zLam hs]
            rw [hkNat, zNatSuccFn_app (mem_natSet.mpr ⟨kNat, rfl⟩)]
            have hSuccMem : pair one (natCode.{u} kNat) ∈ᶻ natSet.{u} := mem_natSet.mpr ⟨kNat + 1, rfl⟩
            rw [zApp_zLam hSuccMem, zApp_zLam (mem_natSet.mpr ⟨kNat, rfl⟩)]
            change zNatRecVal _ _ (natCode (kNat + 1)) = _
            rw [zNatRecVal_code, zNatRecVal_code]
            rfl
          · simp [Prelude.natBlock, MutualInductiveSpec.single, MutualInductiveSpec.allCtors] at hCtor
        -- Case B: Nonempty.rec (returns `one` — contradicts `eval ty ≠ trueSet`!)
        · subst hLhsEq
          have hEvalOne : eval T senv val ρ
              (VExpr.apps (.const Prelude.nonemptyBlock.types[0].recName recUs)
                (params ++ motives ++ minors ++ idxs ++
                  [VExpr.apps (.const c.name indUs) (params' ++ fieldArgs)])) = one := by
            have hFold : ∀ (xs : List VExpr) (acc : VExpr),
                eval T senv val ρ acc = one → eval T senv val ρ (xs.foldl .app acc) = one := by
              intro xs
              induction xs with
              | nil => intro acc h; exact h
              | cons x rest ih =>
                  intro acc h
                  apply ih
                  simp only [eval, h]
                  unfold zApp; rw [ite_eq_left rfl]
            apply hFold
            change senv "Nonempty.rec" (recUs.map (VLevel.eval val)) = one
            rw [hEnv.prelude_agree "Nonempty.rec" (by decide)]
            simp [preludeSemEnv]
          have hOneMem : one ∈ᶻ eval T senv val ρ ty := hEvalOne ▸ hLhs.mem
          exact False.elim (hTrue ((T.goodSet_isSemType hLhs.good).1 hOneMem))
        -- Case C: Eq.rec
        · rcases recUs with _ | ⟨uRec, _ | ⟨uEq, _ | _⟩⟩ <;> try (cases hRecLen; done)
          rcases params with _ | ⟨α, _ | ⟨a, _ | _⟩⟩ <;> try (cases hPLen; done)
          rcases motives with _ | ⟨m, _ | _⟩ <;> try (cases hMLen; done)
          rcases minors with _ | ⟨minExpr, _ | _⟩ <;> try (cases hMinLen; done)
          rcases idxs with _ | ⟨b, _ | _⟩ <;> try (cases hIdxLen; done)
          rcases globalCtorIdx with _ | g'
          · have hC : c = Prelude.eqBlock.types[0].ctors[0] :=
              (Prod.mk.inj (Option.some.inj (hCtor.symm.trans rfl))).2
            subst hC
            have hM : minor = minExpr := Option.some.inj (hMinor.symm.trans rfl)
            subst hM
            rcases fieldArgs with _ | _ <;> try (cases hFLen; done)
            subst hLhsEq; subst hRhsEq
            simp only [VExpr.apps, List.foldl, List.nil_append, List.cons_append,
              InductiveTypeSpec.recName] at hLhs ⊢
            obtain ⟨_, _, hSub5, _, _, hNe5⟩ := spine_up hLhs hTrue
            obtain ⟨_, _, hSub4, _, _, hNe4⟩ := spine_up hSub5 hNe5
            obtain ⟨_, _, hSub3, _, _, hNe3⟩ := spine_up hSub4 hNe4
            obtain ⟨_, _, hSub2, _, _, hNe2⟩ := spine_up hSub3 hNe3
            obtain ⟨_, _, hSub1, _, _, hNe1⟩ := spine_up hSub2 hNe2
            have hHeadEq : eval T senv val ρ (.const "Eq.rec" [uRec, uEq]) =
                zEqRecFn (T.uAt (uRec.eval val)) (T.uAt (uEq.eval val)) := by
              simp only [eval, List.map_cons, List.map_nil]
              rw [hEnv.prelude_agree "Eq.rec" (by decide)]; rfl
            have hHeadMem : eval T senv val ρ (.const "Eq.rec" [uRec, uEq]) ∈ᶻ
                zPi (T.uAt (uEq.eval val)) (fun α' =>
                  zPi α' (fun a' =>
                    zPi (zPi α' fun b' => zPi (zEqVal a' b') fun _ => T.uAt (uRec.eval val)) (fun m' =>
                      zPi (zApp (zApp m' a') one) (fun _ =>
                        zPi α' (fun b' =>
                          zPi (zEqVal a' b') (fun h' => zApp (zApp m' b') h')))))) := by
              rw [hHeadEq]; unfold zEqRecFn
              refine (zLam_sound T fun α' _ => zLam_sound T fun a' ha' =>
                zLam_sound T fun m' hm' => zLam_sound T fun min' hmin' =>
                  zLam_sound T fun b' _ => zLam_sound T fun h' hh' => ?_).1
              have ⟨hab, hh1⟩ := zEqVal_eq_trueSet_of_mem hh'
              subst hab; subst hh1
              have hMa := zApp_mem hm' ha'
              exact ⟨hmin', T.uAt_elem_good _ (zApp_mem hMa hh')⟩
            obtain ⟨hα, hM1⟩ := spine_arg_mem hSub1 hNe1 hHeadMem
            obtain ⟨ha, hM2⟩ := spine_arg_mem hSub2 hNe2 hM1
            obtain ⟨hm, hM3⟩ := spine_arg_mem hSub3 hNe3 hM2
            obtain ⟨hmin, hM4⟩ := spine_arg_mem hSub4 hNe4 hM3
            obtain ⟨hb, hM5⟩ := spine_arg_mem hSub5 hNe5 hM4
            obtain ⟨hmaj, _⟩ := spine_arg_mem hLhs hTrue hM5
            change zApp (zApp (zApp (zApp (zApp (zApp (senv "Eq.rec" [uRec.eval val, uEq.eval val]) _) _) _) _) _) _ = _
            rw [hEnv.prelude_agree "Eq.rec" (by decide)]
            simp only [preludeSemEnv, zEqRecFn]
            rw [zApp_zLam hα, zApp_zLam ha, zApp_zLam hm, zApp_zLam hmin, zApp_zLam hb, zApp_zLam hmaj]
          · simp [Prelude.eqBlock, MutualInductiveSpec.single, MutualInductiveSpec.allCtors] at hCtor
        -- Case D: Iff.rec
        · rcases recUs with _ | ⟨uRec, _ | _⟩ <;> try (cases hRecLen; done)
          rcases params with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (cases hPLen; done)
          rcases motives with _ | ⟨m, _ | _⟩ <;> try (cases hMLen; done)
          rcases minors with _ | ⟨minExpr, _ | _⟩ <;> try (cases hMinLen; done)
          rcases idxs with _ | _ <;> try (cases hIdxLen; done)
          rcases globalCtorIdx with _ | g'
          · have hC : c = Prelude.iffBlock.types[0].ctors[0] :=
              (Prod.mk.inj (Option.some.inj (hCtor.symm.trans rfl))).2
            subst hC
            have hM : minExpr = minor := (Option.some.inj (hMinor.symm.trans rfl)).symm
            rcases hM with rfl
            rcases fieldArgs with _ | ⟨mp, _ | ⟨mpr, _ | _⟩⟩ <;> try (cases hFLen; done)
            subst hLhsEq; subst hRhsEq
            have hLhsRed :
                VExpr.apps (.const Prelude.iffBlock.types[0].recName [uRec])
                  ([a, b] ++ [m] ++ [minExpr] ++ [] ++
                    [VExpr.apps (.const Prelude.iffBlock.types[0].ctors[0].name indUs)
                      (params' ++ [mp, mpr])]) =
                .app (.app (.app (.app (.app (.const "Iff.rec" [uRec]) a) b) m) minExpr)
                  (VExpr.apps (.const "Iff.intro" indUs) (params' ++ [mp, mpr])) := rfl
            have hRhsRed :
                VExpr.apps minExpr
                  ([mp, mpr] ++ buildRecCalls Prelude.iffBlock [uRec] [a, b] [m] [minExpr]
                    Prelude.iffBlock.types[0].ctors[0] [mp, mpr]) =
                .app (.app minExpr mp) mpr := rfl
            rw [hLhsRed] at hLhs ⊢
            rw [hRhsRed] at hRhs ⊢
            obtain ⟨_, _, hSub4, _, _, hNe4⟩ := spine_up hLhs hTrue
            obtain ⟨_, _, hSub3, _, _, hNe3⟩ := spine_up hSub4 hNe4
            obtain ⟨_, _, hSub2, _, _, hNe2⟩ := spine_up hSub3 hNe3
            obtain ⟨_, _, hSub1, _, _, hNe1⟩ := spine_up hSub2 hNe2
            have hHeadEq : eval T senv val ρ (.const "Iff.rec" [uRec]) =
                zIffRecFn (T.uAt (uRec.eval val)) := by
              simp only [eval, List.map_cons, List.map_nil]
              rw [hEnv.prelude_agree "Iff.rec" (by decide)]; rfl
            have hHeadMem : eval T senv val ρ (.const "Iff.rec" [uRec]) ∈ᶻ
                zPi propSet (fun a' =>
                  zPi propSet (fun b' =>
                    zPi (zPi (zIffVal a' b') fun _ => T.uAt (uRec.eval val)) (fun m' =>
                      zPi (zPi (zPi a' fun _ => b') fun _ => zPi (zPi b' fun _ => a') fun _ => zApp m' one) (fun _ =>
                        zPi (zIffVal a' b') (fun t' => zApp m' t'))))) := by
              rw [hHeadEq]; unfold zIffRecFn
              refine (zLam_sound T fun a' ha' => zLam_sound T fun b' _ =>
                zLam_sound T fun m' hm' => zLam_sound T fun min' hmin' =>
                  zLam_sound T fun t' ht' => ?_).1
              have ⟨hab, ht1⟩ := zIffVal_eq_trueSet_of_mem ht'
              subst hab; subst ht1
              have hSelf : one ∈ᶻ zPi a' (fun _ => a') := by rw [zPi_prop_self ha']; exact one_mem_trueSet
              have h1 := zApp_mem hmin' hSelf
              have h2 := zApp_mem h1 hSelf
              exact ⟨h2, T.uAt_elem_good _ (zApp_mem hm' ht')⟩
            obtain ⟨ha, hM1⟩ := spine_arg_mem hSub1 hNe1 hHeadMem
            obtain ⟨hb, hM2⟩ := spine_arg_mem hSub2 hNe2 hM1
            obtain ⟨hm, hM3⟩ := spine_arg_mem hSub3 hNe3 hM2
            obtain ⟨hmin, hM4⟩ := spine_arg_mem hSub4 hNe4 hM3
            obtain ⟨hmaj, _⟩ := spine_arg_mem hLhs hTrue hM4
            have ⟨hab, _⟩ := zIffVal_eq_trueSet_of_mem hmaj
            -- From `hRhs = (minExpr mp mpr)`, extract `eval mp = one` and `eval mpr = one`!
            obtain ⟨_, _, hRhs1, _, _, hRhsNe1⟩ := spine_up hRhs hTrue
            obtain ⟨hmp, hRhsM1⟩ := spine_arg_mem hRhs1 hRhsNe1 hmin
            obtain ⟨hmpr, _⟩ := spine_arg_mem hRhs hTrue hRhsM1
            have hmp1 : eval T senv val ρ mp = one := by
              rw [← hab, zPi_prop_self ha, trueSet, mem_singleton] at hmp; exact hmp
            have hmpr1 : eval T senv val ρ mpr = one := by
              rw [← hab, zPi_prop_self ha, trueSet, mem_singleton] at hmpr; exact hmpr
            change zApp (zApp (zApp (zApp (zApp (senv "Iff.rec" [uRec.eval val]) _) _) _) _) _ = _
            rw [hEnv.prelude_agree "Iff.rec" (by decide)]
            simp only [preludeSemEnv, zIffRecFn]
            rw [zApp_zLam ha, zApp_zLam hb, zApp_zLam hm, zApp_zLam hmin, zApp_zLam hmaj]
            simp only [eval, hmp1, hmpr1]
          · simp [Prelude.iffBlock, MutualInductiveSpec.single, MutualInductiveSpec.allCtors] at hCtor
        -- Case E: False.rec (0 constructors — vacuous!)
        · simp [Prelude.falseBlock, MutualInductiveSpec.single, MutualInductiveSpec.allCtors] at hCtor)
    -- 31. IsDefEq.proj_red
    (fun {ctx structName block t c us params fieldArgs idx fi lhs ty}
        _ _ _ _ _ _ hLhsEq _ _ ihLhs ihFi val ρ hVal hSat => by
      subst hLhsEq
      have hLhs := ihLhs val ρ hVal hSat
      have hFi := ihFi val ρ hVal hSat
      have hOne : one ∈ᶻ eval T senv val ρ ty := hLhs.mem
      have hTrue : eval T senv val ρ ty = trueSet := (T.goodSet_isSemType hLhs.good).1 hOne
      have hFi1 : eval T senv val ρ fi = one := by
        have hm := hFi.mem; rw [hTrue, trueSet, mem_singleton] at hm; exact hm
      exact ⟨by simp only [eval]; exact hFi1.symm, hLhs.mem, hLhs.good⟩)
    -- 32. IsDefEq.struct_eta (vacuous: neither `Iff` nor `Nonempty` has `t.level.IsPos`)
    (fun {ctx structName block t c us params s sTy etaTerm}
        hLk _ _ _ hPos _ _ _ _ _ _ _ _ _ _ => by
      have hStruct : Prelude.leanPreludeEnv.lookupStructure structName = some (block, t, c) := by
        unfold Env.lookupStructure at hLk ⊢
        rw [hEnv.lookup_ind] at hLk; exact hLk
      rcases leanPreludeEnv_lookupStructure_cases hStruct with
        ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩
      · exact False.elim (Nat.not_lt_zero 0 (hPos (fun _ => 0)))
      · exact False.elim (Nat.not_lt_zero 0 (hPos (fun _ => 0))))
    -- 33. IsDefEq.nat_lit_zero
    (fun _ _ val _ _ _ => by
      simp only [eval, List.map_nil]
      rw [hEnv.prelude_agree "Nat.zero" (by decide), hEnv.prelude_agree "Nat" (by decide)]
      simp only [preludeSemEnv]
      exact ⟨trivial, mem_natSet.mpr ⟨0, rfl⟩, .natSet⟩)
    -- 34. IsDefEq.nat_lit_succ
    (fun {ctx n} _ _ val _ _ _ => by
      simp only [eval, List.map_nil]
      rw [hEnv.prelude_agree "Nat.succ" (by decide), hEnv.prelude_agree "Nat" (by decide)]
      simp only [preludeSemEnv]
      rw [zNatSuccFn_app (mem_natSet.mpr ⟨n, rfl⟩)]
      exact ⟨rfl, mem_natSet.mpr ⟨n + 1, rfl⟩, .natSet⟩)
    -- 35. IsDefEq.str_lit_red
    (fun {ctx s} _ ih val ρ hVal hSat => by
      have hS := ih val ρ hVal hSat
      have hMem := hS.mem
      rw [eval_expandStrLit] at hMem
      exact ⟨(eval_expandStrLit T senv val ρ s).symm, hMem, hS.good⟩)
    ctx e ty h

/-! ### Extending `EnvSound` Across Arbitrary `defnDecl` / `opaqueDecl` Steps -/

private theorem containsName_cons {d : Decl} {env : Env} {c : String}
    (h : env.containsName c = true) : Env.containsName (d :: env) c = true := by
  simp only [Env.containsName, Env.lookupConst] at h ⊢
  cases hD : d.lookupConst c <;> simp_all

private theorem envSound_step_def.{u} {k : Nat} (T : FinUnivTower.{u} k) (hk : 1 ≤ k)
    {env : Env} {senv : SemEnv.{u}} (hEnv : EnvSound T env senv)
    (hPreSub : ∀ c, Prelude.leanPreludeEnv.containsName c = true → env.containsName c = true)
    {name : String} {lparams : List String} {ty valExpr : VExpr} {uSort : VLevel}
    (hFresh : env.containsName name = false)
    (hTy : HasType (some k) env lparams [] ty (.sort uSort))
    (hValExpr : HasType (some k) env lparams [] valExpr ty)
    (isOpaque : Bool) :
    let d := if isOpaque then Decl.opaqueDecl name lparams ty valExpr
             else Decl.defnDecl name lparams ty valExpr
    EnvSound T (d :: env)
      (senv.insert name (fun ls => eval T senv (bindLevels lparams ls) [] valExpr)) := by
  intro d
  let senv' := senv.insert name (fun ls => eval T senv (bindLevels lparams ls) [] valExpr)
  have hAgreeOld : ∀ c, env.containsName c = true → senv' c = senv c := by
    intro c hc
    have hne : c ≠ name := fun heq => by rw [heq, hFresh] at hc; cases hc
    funext ls
    simp only [senv', SemEnv.insert, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  have hClosedTy : ExprClosedIn env lparams 0 ty := hasType_exprClosed hTy
  have hClosedVal : ExprClosedIn env lparams 0 valExpr := hasType_exprClosed hValExpr
  have hDLookup : ∀ c, d.lookupConst c =
      if name == c then some ⟨lparams, ty, if isOpaque then none else some valExpr⟩ else none := by
    intro c; cases isOpaque <;> rfl
  refine {
    prelude_agree := fun c hc => by
      change senv' c = preludeSemEnv T c
      rw [hAgreeOld c (hPreSub c hc), hEnv.prelude_agree c hc]
    lookup_ind := fun c => by
      have : Env.lookupInductive (d :: env) c = env.lookupInductive c := by
        cases isOpaque <;> rfl
      rw [this, hEnv.lookup_ind c]
    const_closed := fun c info hLk => by
      simp only [Env.lookupConst, hDLookup] at hLk
      by_cases hnc : (name == c) = true
      · simp only [hnc, ↓reduceIte, Option.some.injEq] at hLk
        subst hLk
        refine ⟨ExprClosedIn.mono (fun _ => containsName_cons) hClosedTy, fun v hv => ?_⟩
        cases isOpaque
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv
          subst hv
          exact ExprClosedIn.mono (fun _ => containsName_cons) hClosedVal
        · simp at hv
      · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hLk
        have hOld := hEnv.const_closed c info hLk
        exact ⟨ExprClosedIn.mono (fun _ => containsName_cons) hOld.1,
          fun v hv => ExprClosedIn.mono (fun _ => containsName_cons) (hOld.2 v hv)⟩
    const_sound := fun c info args lps val hLk hLen hArgs hVal => by
      simp only [Env.lookupConst, hDLookup] at hLk
      by_cases hnc : (name == c) = true
      · have hEqName : c = name := (beq_iff_eq.mp hnc).symm
        subst hEqName
        simp only [hnc, ↓reduceIte, Option.some.injEq] at hLk
        subst hLk
        let ls := args.map (VLevel.eval val)
        have hlsLt : ∀ n ∈ ls, n < k := by
          intro n hn
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hn
          exact (hArgs u hu).2 val hVal
        have hBindLt : ∀ x, bindLevels lparams ls x < k := bindLevels_lt hk lparams ls hlsLt
        have hBindEq : ∀ x, x ∈ lparams → bindLevels lparams ls x = instVal lparams args val x :=
          bindLevels_eq_instVal lparams args val hLen
        have hS := soundness_tower T hk hEnv hValExpr (bindLevels lparams ls) [] hBindLt .nil
        have hSenvVal : senv' c ls = eval T senv (bindLevels lparams ls) [] valExpr := by
          simp only [senv', SemEnv.insert, beq_self_eq_true, ↓reduceIte]
        have hTyEq :
            eval T senv (bindLevels lparams ls) [] ty =
            eval T senv' val [] (ty.instLevels lparams args) := by
          rw [eval_instLevels]
          exact eval_congr_closed T (fun x hx => (hAgreeOld x hx).symm) hBindEq 0 [] ty hClosedTy
        have hValEq :
            eval T senv (bindLevels lparams ls) [] valExpr =
            eval T senv' val [] (valExpr.instLevels lparams args) := by
          rw [eval_instLevels]
          exact eval_congr_closed T (fun x hx => (hAgreeOld x hx).symm) hBindEq 0 [] valExpr hClosedVal
        change senv' c ls ∈ᶻ eval T senv' val [] (ty.instLevels lparams args) ∧
          GoodSet T.U (eval T senv' val [] (ty.instLevels lparams args)) ∧
          ∀ body, (if isOpaque then none else some valExpr) = some body →
            senv' c ls = eval T senv' val [] (body.instLevels lparams args)
        rw [hSenvVal, ← hTyEq]
        refine ⟨hS.mem, hS.good, fun body hbody => ?_⟩
        cases isOpaque
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbody
          subst hbody; exact hValEq
        · simp at hbody
      · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hLk
        have hOld := hEnv.const_sound c info args lps val hLk hLen hArgs hVal
        have hOldClosed := hEnv.const_closed c info hLk
        have hCIn : env.containsName c = true := by simp [Env.containsName, hLk]
        have hTyEq :
            eval T senv' val [] (info.type.instLevels info.lparams args) =
            eval T senv val [] (info.type.instLevels info.lparams args) := by
          rw [eval_instLevels, eval_instLevels]
          exact eval_congr_closed T hAgreeOld (fun _ _ => rfl) 0 [] info.type hOldClosed.1
        change senv' c (args.map (VLevel.eval val)) ∈ᶻ
            eval T senv' val [] (info.type.instLevels info.lparams args) ∧
          GoodSet T.U (eval T senv' val [] (info.type.instLevels info.lparams args)) ∧
          ∀ body, info.value? = some body →
            senv' c (args.map (VLevel.eval val)) =
              eval T senv' val [] (body.instLevels info.lparams args)
        rw [hAgreeOld c hCIn, hTyEq]
        refine ⟨hOld.1, hOld.2.1, fun body hbody => ?_⟩
        have hBodyEq :
            eval T senv' val [] (body.instLevels info.lparams args) =
            eval T senv val [] (body.instLevels info.lparams args) := by
          rw [eval_instLevels, eval_instLevels]
          exact eval_congr_closed T hAgreeOld (fun _ _ => rfl) 0 [] body (hOldClosed.2 body hbody)
        rw [hBodyEq]
        exact hOld.2.2 body hbody
  }

/-- Every environment extending `Prelude.leanPreludeEnv` by valid `defnDecl`/`opaqueDecl` steps
    under bound `some k` (`k ≥ 1`) admits a sound interpretation in any `FinUnivTower.{u} k`! -/
theorem extendsLeanBoundedDefs_sound.{u} {k : Nat} (T : FinUnivTower.{u} k) (hk : 1 ≤ k)
    {env : Env} (hExt : ExtendsLeanBoundedDefs k env) :
    (∃ senv : SemEnv.{u}, EnvSound T env senv) ∧
    (∀ c, Prelude.leanPreludeEnv.containsName c = true → env.containsName c = true) := by
  induction hExt with
  | refl =>
      exact ⟨⟨preludeSemEnv T, preludeEnvSound T hk⟩, fun _ h => h⟩
  | step _ hStep ih =>
      obtain ⟨⟨senv, hEnv⟩, hSub⟩ := ih
      cases hStep with
      | defn hFresh _ hTy hVal =>
          exact ⟨⟨_, envSound_step_def T hk hEnv hSub hFresh hTy hVal false⟩,
            fun c hc => containsName_cons (hSub c hc)⟩
      | «opaque» hFresh _ hTy hVal =>
          exact ⟨⟨_, envSound_step_def T hk hEnv hSub hFresh hTy hVal true⟩,
            fun c hc => containsName_cons (hSub c hc)⟩

end Soundness

/-! ## Part 5: Unconditional Fixed Finite-Universe Consistency (`k = 1, 2, 3, 4, ...`)

From any `k`-level Grothendieck tower `T : FinUnivTower.{u} k` (`k ≥ 1`), we immediately
obtain `ConLeanBoundedDefs k`. Instantiating `T` with `tower1`, `tower2`, `tower3`, `tower4`
proves `ConLeanBoundedDefs 1`..`ConLeanBoundedDefs 4` unconditionally inside Lean 4
with **zero extra axioms** and **zero `sorry`**!
-/

/-- Any `k`-level Grothendieck universe tower (`k ≥ 1`) proves `ConLeanBoundedDefs k`. -/
theorem finUnivTower_consistent.{u} {k : Nat} (T : FinUnivTower.{u} k) (hk : 1 ≤ k) :
    ConLeanBoundedDefs k := by
  rintro ⟨env, lparams, proof, hExt, _, hTy⟩
  obtain ⟨⟨senv, hEnv⟩, _⟩ := Soundness.extendsLeanBoundedDefs_sound T hk hExt
  have hSem := (Soundness.soundness_tower T hk hEnv hTy (fun _ => 0) [] (fun _ => hk) .nil).mem
  simp only [Soundness.eval, List.map_nil] at hSem
  rw [hEnv.prelude_agree "False" (by decide)] at hSem
  simp only [Soundness.preludeSemEnv] at hSem
  exact not_mem_empty _ hSem

/-- Unconditional consistency at universe bound `k = 1` (`Sort 0 = Prop`, plus `Nat : Type 0`,
    `propext`, `Quot.sound`, `Classical.choice`, and arbitrary definitions/opaques).
    Constructed in `ZFSet.{1} : Type 2`. -/
theorem conLeanBoundedDefs_1 : ConLeanBoundedDefs 1 :=
  finUnivTower_consistent FinUnivTower.tower1 (by omega)

/-- Unconditional consistency at universe bound `k = 2` (`Sort 0` and `Sort 1`,
    plus full Lean 4 prelude, axioms, `Quot`, `Nat`, and arbitrary definitions/opaques).
    Constructed in `ZFSet.{2} : Type 3`. -/
theorem conLeanBoundedDefs_2 : ConLeanBoundedDefs 2 :=
  finUnivTower_consistent FinUnivTower.tower2 (by omega)

/-- Unconditional consistency at universe bound `k = 3` (`Sort 0 .. Sort 2`,
    plus full Lean 4 prelude, axioms, `Quot`, `Nat`, and arbitrary definitions/opaques).
    Constructed in `ZFSet.{3} : Type 4`. -/
theorem conLeanBoundedDefs_3 : ConLeanBoundedDefs 3 :=
  finUnivTower_consistent FinUnivTower.tower3 (by omega)

/-- Unconditional consistency at universe bound `k = 4` (`Sort 0 .. Sort 3`,
    plus full Lean 4 prelude, axioms, `Quot`, `Nat`, and arbitrary definitions/opaques).
    Constructed in `ZFSet.{4} : Type 5`. -/
theorem conLeanBoundedDefs_4 : ConLeanBoundedDefs 4 :=
  finUnivTower_consistent FinUnivTower.tower4 (by omega)

end ConLean.FiniteUniv
