import ConLean.Kernel

namespace ConLean

/-! # `ConLean`: The Formal Consistency Statement of Lean 4

`ConLean : Prop` states that no valid Lean 4 development—starting from Lean 4's standard
prelude (`False`, `Iff`, `Eq`, `Nonempty`, `Nat`, `Quot`, and the three axioms `propext`,
`Quot.sound`, `Classical.choice`) and extending only by type-checked transparent definitions,
opaque definitions, and strictly positive (possibly mutual) inductive families—can derive a
closed term of type `False`.

Because `IsDefEq` is **typed** (`Γ ⊢ e₁ ≡ e₂ : A`), `SubsingletonElimOK` is **semantic**
(`∀ val, 0 < l.eval val`), and constructor checking uses the **type-former-only** environment,
this specification avoids the standard untyped-defeq and universe-polymorphism exploits.
-/

/-- **`ConLean`**: Consistency of Lean 4 (full unbounded universe hierarchy, with
    `propext`, `Quot.sound`, `Classical.choice`, `Quot`, projections, structure η,
    `Nat` literals, definitions, opaques, and strictly positive mutual inductives). -/
def ConLean : Prop :=
  ¬ ∃ (env : Env) (lparams : List String) (proof : VExpr),
    ExtendsLean env ∧
    lparams.Nodup ∧
    HasType none env lparams [] proof (.const "False" [])

/-- **`ConLeanPure`**: Consistency of Lean 4's constructive core (starting from `[False]`
    with NO classical or quotient axioms). -/
def ConLeanPure : Prop :=
  ¬ ∃ (env : Env) (lparams : List String) (proof : VExpr),
    ExtendsPureLean env ∧
    lparams.Nodup ∧
    HasType none env lparams [] proof (.const "False" [])

/-- **`ConLeanBounded k`**: Consistency of the universe-bounded fragment where EVERY
    universe level throughout the entire environment AND the entire typing/defeq derivation
    is bounded strictly below `k`. -/
def ConLeanBounded (k : Nat) : Prop :=
  ¬ ∃ (env : Env) (lparams : List String) (proof : VExpr),
    ExtendsLeanBounded k env ∧
    lparams.Nodup ∧
    HasType (some k) env lparams [] proof (.const "False" [])

private theorem VLevel.Valid.toUnbounded {k lparams l}
    (h : VLevel.Valid (some k) lparams l) : VLevel.Valid none lparams l :=
  ⟨h.1, trivial⟩

theorem HasType.toUnbounded {k env lparams ctx e ty}
    (h : HasType (some k) env lparams ctx e ty) :
    HasType none env lparams ctx e ty :=
  @HasType.rec (some k) env lparams
    (motive_1 := fun ctx e ty _ => HasType none env lparams ctx e ty)
    (motive_2 := fun ctx e₁ e₂ ty _ => IsDefEq none env lparams ctx e₁ e₂ ty)
    (fun h => .bvar h)
    (fun hu => .sort hu.toUnbounded)
    (fun h1 h2 h3 => .const h1 h2 (fun u hu => (h3 u hu).toUnbounded))
    (fun _ _ ihf iha => .app ihf iha)
    (fun _ _ ihA ihb => .lam ihA ihb)
    (fun _ _ ihA ihB => .forallE ihA ihB)
    (fun _ _ _ ihA ihv ihb => .letE ihA ihv ihb)
    (fun h1 h2 h3 h4 _ h6 h7 h8 ih5 =>
      .proj h1 h2 (fun u hu => (h3 u hu).toUnbounded) h4 ih5 h6 h7 h8)
    (fun h1 h2 h3 h4 _ h6 h7 _ ih5 ih8 =>
      .proj_prop h1 h2 (fun u hu => (h3 u hu).toUnbounded) h4 ih5 h6 h7 ih8)
    (fun h1 h2 => .natLit h1 h2.toUnbounded)
    (fun _ ih => .strLit ih)
    (fun _ _ ihe ihEq => .conv ihe ihEq)
    (fun _ ih => .refl ih)
    (fun _ ih => .symm ih)
    (fun _ _ ih1 ih2 => .trans ih1 ih2)
    (fun _ _ ih1 ih2 => .conv ih1 ih2)
    (fun h1 h2 h3 => .sort_congr h1.toUnbounded h2.toUnbounded h3)
    (fun h1 h2 h3 h4 h5 h6 =>
      .const_congr h1 h2 h3 (fun u hu => (h4 u hu).toUnbounded)
        (fun u hu => (h5 u hu).toUnbounded) h6)
    (fun _ _ ihf iha => .app_congr ihf iha)
    (fun _ _ ihA ihb => .lam_congr ihA ihb)
    (fun _ _ ihA ihB => .forall_congr ihA ihB)
    (fun _ _ _ ihA ihv ihb => .let_congr ihA ihv ihb)
    (fun _ _ _ ihs ih1 ih2 => .proj_congr ihs ih1 ih2)
    (fun _ _ _ ihA ihb iha => .beta ihA ihb iha)
    (fun _ _ _ ihA ihv ihb => .zeta ihA ihv ihb)
    (fun h1 h2 => .ldelta h1 h2)
    (fun h1 h2 h3 h4 => .delta h1 h2 h3 (fun u hu => (h4 u hu).toUnbounded))
    (fun _ ihf => .eta ihf)
    (fun _ _ _ ihP ih1 ih2 => .proof_irrel ihP ih1 ih2)
    (fun h1 h2 h3 _ _ ih4 ih5 => .quot_red h1 h2.toUnbounded h3.toUnbounded ih4 ih5)
    (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ _ ih15 ih16 =>
      .iota h1 h2 (fun u hu => (h3 u hu).toUnbounded) h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
        ih15 ih16)
    (fun h1 h2 h3 h4 h5 h6 h7 _ _ ih8 ih9 =>
      .proj_red h1 h2 (fun u hu => (h3 u hu).toUnbounded) h4 h5 h6 h7 ih8 ih9)
    (fun h1 h2 h3 h4 h5 h6 h7 _ _ ih8 ih9 =>
      .struct_eta h1 h2 (fun u hu => (h3 u hu).toUnbounded) h4 h5 h6 h7 ih8 ih9)
    (fun h1 h2 => .nat_lit_zero h1 h2.toUnbounded)
    (fun h1 h2 => .nat_lit_succ h1 h2.toUnbounded)
    (fun _ ih => .str_lit_red ih)
    ctx e ty h

theorem TelescopeWF.toUnbounded {k env lparams ctx tys ctx'}
    (h : TelescopeWF (some k) env lparams ctx tys ctx') :
    TelescopeWF none env lparams ctx tys ctx' := by
  induction h with
  | nil => exact .nil
  | cons hTy _ ih => exact .cons hTy.toUnbounded ih

theorem CtorFieldsWF.toUnbounded {k env block t ctx j fs ctx'}
    (h : CtorFieldsWF (some k) env block t ctx j fs ctx') :
    CtorFieldsWF none env block t ctx j fs ctx' := by
  induction h with
  | nil => exact .nil
  | nonRec hTy hLe _ ih => exact .nonRec hTy.toUnbounded hLe ih
  | recArg hIdx hTele hSort _ ih =>
      rcases hSort with ⟨u, hTy, hLe⟩
      exact .recArg hIdx hTele.toUnbounded ⟨u, hTy.toUnbounded, hLe⟩ ih

theorem SubsingletonElimOK.toUnbounded {k env block}
    (h : SubsingletonElimOK (some k) env block) :
    SubsingletonElimOK none env block := by
  unfold SubsingletonElimOK at h ⊢
  by_cases hElim : !block.elimToType
  · simp [hElim]
  · simp only [hElim] at h ⊢
    rcases h with hPos | hRest
    · exact Or.inl hPos
    · right
      cases hTypes : block.types with
      | nil => simp [hTypes] at hRest
      | cons t rest =>
          cases rest with
          | cons _ _ => simp [hTypes] at hRest
          | nil =>
              simp only [hTypes] at hRest ⊢
              cases hCtors : t.ctors with
              | nil => trivial
              | cons c cre =>
                  cases cre with
                  | cons _ _ => simp [hCtors] at hRest
                  | nil =>
                      simp only [hCtors] at hRest ⊢
                      intro j field hf
                      rcases hRest j field hf with hIdx | ⟨ctxP, ctxF, hP, hF, hTy⟩
                      · exact Or.inl hIdx
                      · exact Or.inr ⟨ctxP, ctxF, hP.toUnbounded, hF.toUnbounded, hTy.toUnbounded⟩

theorem InductiveBlockWF.toUnbounded {k env block}
    (h : InductiveBlockWF (some k) env block) :
    InductiveBlockWF none env block where
  types_nonempty := h.types_nonempty
  lparams_nodup := h.lparams_nodup
  names_nodup := h.names_nodup
  names_fresh := h.names_fresh
  strictly_pos := h.strictly_pos
  params_wf := let ⟨ctxP, hP⟩ := h.params_wf; ⟨ctxP, hP.toUnbounded⟩
  types_wf := by
    intro t ht
    obtain ⟨hLvl, ⟨ctxP, ctxPI, hP, hI⟩, hCtors⟩ := h.types_wf t ht
    refine ⟨hLvl.toUnbounded, ⟨ctxP, ctxPI, hP.toUnbounded, hI.toUnbounded⟩, ?_⟩
    intro c hc
    obtain ⟨hLen, ctxP', ctxF, hP', hF, hRet⟩ := hCtors c hc
    exact ⟨hLen, ctxP', ctxF, hP'.toUnbounded, hF.toUnbounded, hRet.toUnbounded⟩
  elim_ok := h.elim_ok.toUnbounded

theorem ValidExtension.toUnbounded {k base env}
    (h : ValidExtension (some k) base env) :
    ValidExtension none base env := by
  induction h with
  | refl => exact .refl
  | step _ hStep ih =>
      cases hStep with
      | defn h1 h2 h3 h4 => exact .step ih (.defn h1 h2 h3.toUnbounded h4.toUnbounded)
      | «opaque» h1 h2 h3 h4 => exact .step ih (.opaque h1 h2 h3.toUnbounded h4.toUnbounded)
      | induct hInd => exact .step ih (.induct hInd.toUnbounded)

/-- Full `ConLean` implies `ConLeanBounded k` for every finite universe bound `k`. -/
theorem conLean_implies_bounded (h : ConLean) (k : Nat) : ConLeanBounded k := by
  rintro ⟨env, lparams, proof, hExt, hNodup, hTy⟩
  exact h ⟨env, lparams, proof, hExt.toUnbounded, hNodup, hTy.toUnbounded⟩

/-! ## Complete Prelude Validation & Sanity Checks

We formally prove (with zero `sorry`s) that:
  1. All 5 prelude inductive blocks (`False`, `Iff`, `Eq`, `Nonempty`, `Nat`) satisfy
     `InductiveBlockWF` in their exact prefix of `Prelude.leanPreludeEnv`.
  2. All 3 foundational axioms (`propext`, `Quot.sound`, `Classical.choice`) have well-formed
     types under our **typed** `HasType` / `IsDefEq` judgment.
  3. Real object-level derivations (polymorphic `id`, `False.rec` with typed β, `Iff`
     structure projection, and `Nat` literal typing/reduction) succeed.
  4. The universe-polymorphic `Two.{u} : Sort u` exploit is mechanically **rejected**.
-/

section PreludeValidation

open Prelude

private abbrev E := leanPreludeEnv

private theorem sort_u_ty (env : Env) (ctx : Context) :
    HasType none env ["u"] ctx (.sort (.param "u")) (.sort (.succ (.param "u"))) :=
  .sort ⟨.param (by simp), trivial⟩

private theorem prop_ty (env : Env) (lps : List String) (ctx : Context) :
    HasType none env lps ctx .prop (.sort .one) :=
  .sort ⟨.zero, trivial⟩

/-- Helper: `HasType.conv` for sort level equivalence. -/
private theorem conv_sort {env lps ctx e u₁ u₂}
    (h : HasType none env lps ctx e (.sort u₁))
    (hu₁ : u₁.WF lps) (hu₂ : u₂.WF lps) (heq : VLevel.Equiv u₁ u₂) :
    HasType none env lps ctx e (.sort u₂) :=
  .conv h (.sort_congr ⟨hu₁, trivial⟩ ⟨hu₂, trivial⟩ heq)

/-! ### 1. Inductive Well-Formedness for Every Prelude Inductive -/

theorem falseBlock_wf : InductiveBlockWF none [] falseBlock where
  types_nonempty := by decide
  lparams_nodup := by decide
  names_nodup := by decide
  names_fresh := by intro n _; simp [Env.containsName, Env.lookupConst]
  strictly_pos := by decide
  params_wf := ⟨[], .nil⟩
  types_wf := by
    intro t ht
    simp [falseBlock, MutualInductiveSpec.single] at ht
    subst ht
    refine ⟨⟨.zero, trivial⟩, ⟨[], [], .nil, .nil⟩, ?_⟩
    intro c hc; simp at hc
  elim_ok := by
    right
    simp [falseBlock, MutualInductiveSpec.single]

private abbrev envAfterFalse : Env := [.inductDecl falseBlock]

theorem iffBlock_wf : InductiveBlockWF none envAfterFalse iffBlock where
  types_nonempty := by decide
  lparams_nodup := by decide
  names_nodup := by decide
  names_fresh := by
    intro n hn
    simp [iffBlock, MutualInductiveSpec.single, MutualInductiveSpec.declaredNames,
      InductiveTypeSpec.declaredNames, InductiveTypeSpec.recName] at hn
    rcases hn with rfl | rfl | rfl <;> rfl
  strictly_pos := by decide
  params_wf :=
    ⟨[.cdecl .prop, .cdecl .prop],
      .cons (prop_ty _ [] []) (.cons (prop_ty _ [] _) .nil)⟩
  types_wf := by
    intro t ht
    simp [iffBlock, MutualInductiveSpec.single] at ht
    subst ht
    refine ⟨⟨.zero, trivial⟩, ?_, ?_⟩
    · exact ⟨[.cdecl .prop, .cdecl .prop], [.cdecl .prop, .cdecl .prop],
        .cons (prop_ty _ [] []) (.cons (prop_ty _ [] _) .nil), .nil⟩
    · intro c hc
      simp at hc; subst hc
      refine ⟨rfl, [.cdecl .prop, .cdecl .prop],
        [ .cdecl (VExpr.arrow (.bvar 1) (.bvar 2))
        , .cdecl (VExpr.arrow (.bvar 1) (.bvar 0))
        , .cdecl .prop, .cdecl .prop ],
        .cons (prop_ty _ [] []) (.cons (prop_ty _ [] _) .nil), ?_, ?_⟩
      · have hMP : HasType none envAfterFalse [] [.cdecl .prop, .cdecl .prop]
            (VExpr.arrow (.bvar 1) (.bvar 0)) .prop :=
          conv_sort (.forallE (.bvar (i := 1) rfl) (.bvar (i := 1) rfl))
            (.imax .zero .zero) .zero (by intro val; simp [VLevel.eval])
        have hMPR : HasType none envAfterFalse []
            [.cdecl (VExpr.arrow (.bvar 1) (.bvar 0)), .cdecl .prop, .cdecl .prop]
            (VExpr.arrow (.bvar 1) (.bvar 2)) .prop :=
          conv_sort (.forallE (.bvar (i := 1) rfl) (.bvar (i := 3) rfl))
            (.imax .zero .zero) .zero (by intro val; simp [VLevel.eval])
        exact .nonRec hMP (Or.inl VLevel.IsZero.zero)
          (.nonRec hMPR (Or.inl VLevel.IsZero.zero) .nil)
      · have hIff : HasType none (envAfterFalse.withTypeFormers iffBlock) []
            [ .cdecl (VExpr.arrow (.bvar 1) (.bvar 2))
            , .cdecl (VExpr.arrow (.bvar 1) (.bvar 0))
            , .cdecl .prop, .cdecl .prop ]
            (.const "Iff" []) (.forallE .prop (.forallE .prop .prop)) :=
          .const (info := ⟨[], iffBlock.indType iffBlock.types[0], none⟩) rfl rfl (by simp)
        exact HasType.app (HasType.app hIff (.bvar (i := 3) rfl)) (.bvar (i := 2) rfl)
  elim_ok := by
    right
    simp only [iffBlock, MutualInductiveSpec.single]
    intro j field hfield
    right
    have hParams : TelescopeWF none envAfterFalse [] [] [.prop, .prop]
        [.cdecl .prop, .cdecl .prop] :=
      .cons (prop_ty _ [] []) (.cons (prop_ty _ [] _) .nil)
    have hMP : HasType none envAfterFalse [] [.cdecl .prop, .cdecl .prop]
        (VExpr.arrow (.bvar 1) (.bvar 0)) .prop :=
      conv_sort (.forallE (.bvar (i := 1) rfl) (.bvar (i := 1) rfl))
        (.imax .zero .zero) .zero (by intro val; simp [VLevel.eval])
    match j with
    | 0 =>
        simp at hfield; subst hfield
        refine ⟨[.cdecl .prop, .cdecl .prop], [.cdecl .prop, .cdecl .prop], hParams, .nil, ?_⟩
        exact conv_sort (.forallE (.bvar (i := 1) rfl) (.bvar (i := 1) rfl))
          (.imax .zero .zero) .zero (by intro val; simp [VLevel.eval])
    | 1 =>
        simp at hfield; subst hfield
        refine ⟨[.cdecl .prop, .cdecl .prop],
          [.cdecl (VExpr.arrow (.bvar 1) (.bvar 0)), .cdecl .prop, .cdecl .prop],
          hParams, .nonRec hMP (Or.inl VLevel.IsZero.zero) .nil, ?_⟩
        exact conv_sort (.forallE (.bvar (i := 1) rfl) (.bvar (i := 3) rfl))
          (.imax .zero .zero) .zero (by intro val; simp [VLevel.eval])
    | j + 2 =>
        simp at hfield

private abbrev envAfterIff : Env := .inductDecl iffBlock :: envAfterFalse

theorem eqBlock_wf : InductiveBlockWF none envAfterIff eqBlock where
  types_nonempty := by decide
  lparams_nodup := by decide
  names_nodup := by decide
  names_fresh := by
    intro n hn
    simp [eqBlock, MutualInductiveSpec.single, MutualInductiveSpec.declaredNames,
      InductiveTypeSpec.declaredNames, InductiveTypeSpec.recName] at hn
    rcases hn with rfl | rfl | rfl <;> rfl
  strictly_pos := by decide
  params_wf :=
    ⟨[.cdecl (.bvar 0), .cdecl (.sort (.param "u"))],
      .cons (sort_u_ty _ []) (.cons (.bvar (i := 0) rfl) .nil)⟩
  types_wf := by
    intro t ht
    simp [eqBlock, MutualInductiveSpec.single] at ht
    subst ht
    refine ⟨⟨.zero, trivial⟩, ?_, ?_⟩
    · refine ⟨[.cdecl (.bvar 0), .cdecl (.sort (.param "u"))],
        [.cdecl (.bvar 1), .cdecl (.bvar 0), .cdecl (.sort (.param "u"))],
        .cons (sort_u_ty _ []) (.cons (.bvar (i := 0) rfl) .nil),
        .cons (.bvar (i := 1) rfl) .nil⟩
    · intro c hc
      simp at hc; subst hc
      refine ⟨rfl, [.cdecl (.bvar 0), .cdecl (.sort (.param "u"))],
        [.cdecl (.bvar 0), .cdecl (.sort (.param "u"))],
        .cons (sort_u_ty _ []) (.cons (.bvar (i := 0) rfl) .nil), .nil, ?_⟩
      have hEq : HasType none (envAfterIff.withTypeFormers eqBlock) ["u"]
          [.cdecl (.bvar 0), .cdecl (.sort (.param "u"))]
          (.const "Eq" [.param "u"])
          ((eqBlock.indType eqBlock.types[0]).instLevels ["u"] [.param "u"]) :=
        .const (info := ⟨["u"], eqBlock.indType eqBlock.types[0], none⟩) rfl rfl
          (by intro v hv; simp at hv; subst hv; exact ⟨.param (by simp), trivial⟩)
      exact HasType.app (HasType.app (HasType.app hEq (.bvar (i := 1) rfl)) (.bvar (i := 0) rfl))
        (.bvar (i := 0) rfl)
  elim_ok := by
    right
    simp only [eqBlock, MutualInductiveSpec.single]
    intro j field hfield
    simp at hfield

private abbrev envAfterEq : Env := .inductDecl eqBlock :: envAfterIff

theorem nonemptyBlock_wf : InductiveBlockWF none envAfterEq nonemptyBlock where
  types_nonempty := by decide
  lparams_nodup := by decide
  names_nodup := by decide
  names_fresh := by
    intro n hn
    simp [nonemptyBlock, MutualInductiveSpec.single, MutualInductiveSpec.declaredNames,
      InductiveTypeSpec.declaredNames, InductiveTypeSpec.recName] at hn
    rcases hn with rfl | rfl | rfl <;> rfl
  strictly_pos := by decide
  params_wf := ⟨[.cdecl (.sort (.param "u"))], .cons (sort_u_ty _ []) .nil⟩
  types_wf := by
    intro t ht
    simp [nonemptyBlock, MutualInductiveSpec.single] at ht
    subst ht
    refine ⟨⟨.zero, trivial⟩,
      ⟨[.cdecl (.sort (.param "u"))], [.cdecl (.sort (.param "u"))],
        .cons (sort_u_ty _ []) .nil, .nil⟩, ?_⟩
    intro c hc
    simp at hc; subst hc
    refine ⟨rfl, [.cdecl (.sort (.param "u"))],
      [.cdecl (.bvar 0), .cdecl (.sort (.param "u"))],
      .cons (sort_u_ty _ []) .nil,
      .nonRec (.bvar (i := 0) rfl) (Or.inl VLevel.IsZero.zero) .nil, ?_⟩
    have hNe : HasType none (envAfterEq.withTypeFormers nonemptyBlock) ["u"]
        [.cdecl (.bvar 0), .cdecl (.sort (.param "u"))]
        (.const "Nonempty" [.param "u"])
        ((nonemptyBlock.indType nonemptyBlock.types[0]).instLevels ["u"] [.param "u"]) :=
      .const (info := ⟨["u"], nonemptyBlock.indType nonemptyBlock.types[0], none⟩) rfl rfl
        (by intro v hv; simp at hv; subst hv; exact ⟨.param (by simp), trivial⟩)
    exact HasType.app hNe (.bvar (i := 1) rfl)
  elim_ok := by simp [SubsingletonElimOK, nonemptyBlock, MutualInductiveSpec.single]

private abbrev envAfterNonempty : Env := .inductDecl nonemptyBlock :: envAfterEq

theorem natBlock_wf : InductiveBlockWF none envAfterNonempty natBlock where
  types_nonempty := by decide
  lparams_nodup := by decide
  names_nodup := by decide
  names_fresh := by
    intro n hn
    simp [natBlock, MutualInductiveSpec.single, MutualInductiveSpec.declaredNames,
      InductiveTypeSpec.declaredNames, InductiveTypeSpec.recName] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> rfl
  strictly_pos := by decide
  params_wf := ⟨[], .nil⟩
  types_wf := by
    intro t ht
    simp [natBlock, MutualInductiveSpec.single] at ht
    subst ht
    refine ⟨⟨.succ .zero, trivial⟩, ⟨[], [], .nil, .nil⟩, ?_⟩
    intro c hc
    simp at hc
    rcases hc with rfl | rfl
    · refine ⟨rfl, [], [], .nil, .nil, ?_⟩
      exact .const (info := ⟨[], natBlock.indType natBlock.types[0], none⟩) rfl rfl
        (by simp [natBlock, MutualInductiveSpec.single])
    · refine ⟨rfl, [], [.cdecl (.const "Nat" [])], .nil, ?_, ?_⟩
      · have hNatTy : HasType none (envAfterNonempty.withTypeFormers natBlock) [] []
            (.const "Nat" []) (.sort .one) :=
          .const (info := ⟨[], natBlock.indType natBlock.types[0], none⟩) rfl rfl (by simp)
        exact .recArg (by decide) .nil ⟨.one, hNatTy, Or.inr (VLevel.Le.refl .one)⟩ .nil
      · exact .const (info := ⟨[], natBlock.indType natBlock.types[0], none⟩) rfl rfl
          (by simp [natBlock, MutualInductiveSpec.single])
  elim_ok := by
    left
    intro t ht
    simp [natBlock, MutualInductiveSpec.single] at ht
    subst ht
    exact VLevel.IsPos.succ .zero

/-! ### 2. Foundational Axiom Types Well-Formed Under Typed `HasType` / `IsDefEq` -/

theorem propext_type_wf :
    HasType none E [] []
      (.forallE .prop
        (.forallE .prop
          (.forallE (VExpr.apps (.const "Iff" []) [.bvar 1, .bvar 0])
            (VExpr.apps (.const "Eq" [.one]) [.prop, .bvar 2, .bvar 1]))))
      .prop := by
  have hRet :
      HasType none E []
        [ .cdecl (VExpr.apps (.const "Iff" []) [.bvar 1, .bvar 0])
        , .cdecl .prop
        , .cdecl .prop ]
        (VExpr.apps (.const "Eq" [.one]) [.prop, .bvar 2, .bvar 1])
        .prop := by
    have hEq : HasType none E []
        [ .cdecl (VExpr.apps (.const "Iff" []) [.bvar 1, .bvar 0])
        , .cdecl .prop
        , .cdecl .prop ]
        (.const "Eq" [.one])
        (.forallE (.sort .one) (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))) :=
      .const (info := ⟨["u"], eqBlock.indType eqBlock.types[0], none⟩) rfl rfl
        (by intro v hv; simp at hv; subst hv; exact ⟨.succ .zero, trivial⟩)
    exact HasType.app (HasType.app (HasType.app hEq (prop_ty E [] _)) (.bvar (i := 2) rfl))
      (.bvar (i := 1) rfl)
  have hIff :
      HasType none E [] [.cdecl .prop, .cdecl .prop]
        (VExpr.apps (.const "Iff" []) [.bvar 1, .bvar 0])
        .prop := by
    have hC : HasType none E [] [.cdecl .prop, .cdecl .prop]
        (.const "Iff" []) (.forallE .prop (.forallE .prop .prop)) :=
      .const (info := ⟨[], iffBlock.indType iffBlock.types[0], none⟩) rfl rfl (by simp)
    exact HasType.app (HasType.app hC (.bvar (i := 1) rfl)) (.bvar (i := 0) rfl)
  have hOut := HasType.forallE (prop_ty E [] _)
    (.forallE (prop_ty E [] _) (.forallE hIff hRet))
  exact conv_sort hOut (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero .zero))) .zero
    (by intro val; simp [VLevel.eval])

theorem classicalChoice_type_wf :
    HasType none E ["u"] []
      (.forallE (.sort (.param "u"))
        (.forallE (.app (.const "Nonempty" [.param "u"]) (.bvar 0))
          (.bvar 1)))
      (.sort (.imax (.succ (.param "u")) (.imax .zero (.param "u")))) := by
  have hNonempty :
      HasType none E ["u"] [.cdecl (.sort (.param "u"))]
        (.app (.const "Nonempty" [.param "u"]) (.bvar 0)) .prop := by
    have hC : HasType none E ["u"] [.cdecl (.sort (.param "u"))]
        (.const "Nonempty" [.param "u"]) (.forallE (.sort (.param "u")) .prop) :=
      .const (info := ⟨["u"], nonemptyBlock.indType nonemptyBlock.types[0], none⟩) rfl rfl
        (by intro v hv; simp at hv; subst hv; exact ⟨.param (by simp), trivial⟩)
    exact HasType.app hC (.bvar (i := 0) rfl)
  exact .forallE (sort_u_ty E []) (.forallE hNonempty (.bvar (i := 1) rfl))

theorem quotSound_type_wf :
    HasType none E ["u"] []
      (.forallE (.sort (.param "u"))
        (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
          (.forallE (.bvar 1)
            (.forallE (.bvar 2)
              (.forallE (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0])
                (VExpr.apps (.const "Eq" [.param "u"])
                  [ VExpr.apps (.const "Quot" [.param "u"]) [.bvar 4, .bvar 3]
                  , VExpr.apps (.const "Quot.mk" [.param "u"]) [.bvar 4, .bvar 3, .bvar 2]
                  , VExpr.apps (.const "Quot.mk" [.param "u"]) [.bvar 4, .bvar 3, .bvar 1] ]))))))
      .prop := by
  let u := VLevel.param "u"
  have hu : u.WF ["u"] := .param (by simp)
  have huList : ∀ v ∈ [u], v.Valid none ["u"] := by
    intro v hv; simp at hv; subst hv; exact ⟨hu, trivial⟩
  let rTy := VExpr.forallE (.bvar 0) (.forallE (.bvar 1) .prop)
  let ctx1 : Context := [.cdecl (.sort u)]
  let ctx2 : Context := .cdecl rTy :: ctx1
  let ctx3 : Context := .cdecl (.bvar 1) :: ctx2
  let ctx4 : Context := .cdecl (.bvar 2) :: ctx3
  let ctx5 : Context := .cdecl (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0]) :: ctx4
  have hrTy : HasType none E ["u"] ctx1 rTy (.sort (.imax u (.imax u .one))) :=
    HasType.forallE (.bvar (i := 0) rfl : HasType none E ["u"] ctx1 (.bvar 0) (.sort u))
      (.forallE (.bvar (i := 1) rfl : HasType none E ["u"] (.cdecl (.bvar 0) :: ctx1) (.bvar 1) (.sort u))
        (prop_ty E ["u"] _))
  have hrab : HasType none E ["u"] ctx4 (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0]) .prop := by
    have hr : HasType none E ["u"] ctx4 (.bvar 2) (.forallE (.bvar 3) (.forallE (.bvar 4) .prop)) :=
      .bvar (i := 2) rfl
    exact HasType.app (HasType.app hr (.bvar (i := 1) rfl)) (.bvar (i := 0) rfl)
  have hQuot : HasType none E ["u"] ctx5
      (VExpr.apps (.const "Quot" [u]) [.bvar 4, .bvar 3]) (.sort u) := by
    have hQ : HasType none E ["u"] ctx5 (.const "Quot" [u]) (QuotSpec.quotType.instLevels ["u"] [u]) :=
      .const (info := ⟨["u"], QuotSpec.quotType, none⟩) rfl rfl huList
    exact HasType.app (HasType.app hQ (.bvar (i := 4) rfl)) (.bvar (i := 3) rfl)
  have hMkA : HasType none E ["u"] ctx5
      (VExpr.apps (.const "Quot.mk" [u]) [.bvar 4, .bvar 3, .bvar 2])
      (VExpr.apps (.const "Quot" [u]) [.bvar 4, .bvar 3]) := by
    have hM : HasType none E ["u"] ctx5 (.const "Quot.mk" [u]) (QuotSpec.quotMkType.instLevels ["u"] [u]) :=
      .const (info := ⟨["u"], QuotSpec.quotMkType, none⟩) rfl rfl huList
    exact HasType.app (HasType.app (HasType.app hM (.bvar (i := 4) rfl)) (.bvar (i := 3) rfl))
      (.bvar (i := 2) rfl)
  have hMkB : HasType none E ["u"] ctx5
      (VExpr.apps (.const "Quot.mk" [u]) [.bvar 4, .bvar 3, .bvar 1])
      (VExpr.apps (.const "Quot" [u]) [.bvar 4, .bvar 3]) := by
    have hM : HasType none E ["u"] ctx5 (.const "Quot.mk" [u]) (QuotSpec.quotMkType.instLevels ["u"] [u]) :=
      .const (info := ⟨["u"], QuotSpec.quotMkType, none⟩) rfl rfl huList
    exact HasType.app (HasType.app (HasType.app hM (.bvar (i := 4) rfl)) (.bvar (i := 3) rfl))
      (.bvar (i := 1) rfl)
  have hEqApp : HasType none E ["u"] ctx5
      (VExpr.apps (.const "Eq" [u])
        [ VExpr.apps (.const "Quot" [u]) [.bvar 4, .bvar 3]
        , VExpr.apps (.const "Quot.mk" [u]) [.bvar 4, .bvar 3, .bvar 2]
        , VExpr.apps (.const "Quot.mk" [u]) [.bvar 4, .bvar 3, .bvar 1] ])
      .prop := by
    have hEq : HasType none E ["u"] ctx5 (.const "Eq" [u])
        ((eqBlock.indType eqBlock.types[0]).instLevels ["u"] [u]) :=
      .const (info := ⟨["u"], eqBlock.indType eqBlock.types[0], none⟩) rfl rfl huList
    exact HasType.app (HasType.app (HasType.app hEq hQuot) hMkA) hMkB
  have hAll :=
    HasType.forallE (sort_u_ty E [])
      (.forallE hrTy
        (.forallE (.bvar (i := 1) rfl)
          (.forallE (.bvar (i := 2) rfl)
            (.forallE hrab hEqApp))))
  exact conv_sort hAll
    (.imax (.succ hu) (.imax (.imax hu (.imax hu (.succ .zero))) (.imax hu (.imax hu (.imax .zero .zero)))))
    .zero (by intro val; simp [VLevel.eval])

/-! ### 3. Object-Level Kernel Derivations (Polymorphism, Typed β, Projections, Nat Literals) -/

theorem poly_id_derivation :
    HasType none E ["u"] []
      (.lam (.sort (.param "u")) (.lam (.bvar 0) (.bvar 0)))
      (.forallE (.sort (.param "u")) (.forallE (.bvar 0) (.bvar 1))) :=
  .lam (sort_u_ty E []) (.lam (.bvar (i := 0) rfl) (.bvar (i := 0) rfl))

theorem ex_falso_derivation :
    HasType none E ["u"] []
      (.lam (.sort (.param "u"))
        (.lam (.const "False" [])
          (VExpr.apps (.const "False.rec" [.param "u"])
            [.lam (.const "False" []) (.bvar 2), .bvar 0])))
      (.forallE (.sort (.param "u")) (.forallE (.const "False" []) (.bvar 1))) := by
  let u := VLevel.param "u"
  have huList : ∀ v ∈ [u], v.Valid none ["u"] := by
    intro v hv; simp at hv; subst hv; exact ⟨.param (by simp), trivial⟩
  let ctx1 : Context := [.cdecl (.sort u)]
  let ctx2 : Context := [.cdecl (.const "False" []), .cdecl (.sort u)]
  have hFalseTy1 : HasType none E ["u"] ctx1 (.const "False" []) .prop :=
    .const (info := ⟨[], falseBlock.indType falseBlock.types[0], none⟩) rfl rfl (by simp)
  have hFalseTy2 : HasType none E ["u"] ctx2 (.const "False" []) .prop :=
    .const (info := ⟨[], falseBlock.indType falseBlock.types[0], none⟩) rfl rfl (by simp)
  have hRec : HasType none E ["u"] ctx2 (.const "False.rec" [u])
      ((falseBlock.recType 0 falseBlock.types[0]).instLevels falseBlock.recLParams [u]) :=
    .const (info := ⟨falseBlock.recLParams, falseBlock.recType 0 falseBlock.types[0], none⟩)
      rfl rfl huList
  have hMotive : HasType none E ["u"] ctx2
      (.lam (.const "False" []) (.bvar 2))
      (.forallE (.const "False" []) (.sort u)) :=
    .lam hFalseTy2 (.bvar (i := 2) rfl)
  have hApp2 := HasType.app (HasType.app hRec hMotive) (.bvar (i := 0) rfl)
  -- Typed β-reduction at `Sort u` converts `(fun _ : False => P) h` to `P`!
  have hBeta : IsDefEq none E ["u"] ctx2
      (.app (.lam (.const "False" []) (.bvar 2)) (.bvar 0))
      (.bvar 1) (.sort u) :=
    .beta hFalseTy2 (.bvar (i := 2) rfl) (.bvar (i := 0) rfl)
  exact .lam (sort_u_ty E []) (.lam hFalseTy1 (.conv hApp2 hBeta))

/-- Primitive structure projection on `Iff`: `fun (a b : Prop) (h : Iff a b) => h.0 : a → b`. -/
theorem iff_mp_proj_derivation :
    HasType none E [] []
      (.lam .prop (.lam .prop
        (.lam (VExpr.apps (.const "Iff" []) [.bvar 1, .bvar 0])
          (.proj "Iff" 0 (.bvar 0)))))
      (.forallE .prop (.forallE .prop
        (.forallE (VExpr.apps (.const "Iff" []) [.bvar 1, .bvar 0])
          (VExpr.arrow (.bvar 2) (.bvar 1))))) := by
  let ctx2 : Context := [.cdecl .prop, .cdecl .prop]
  let iffAB := VExpr.apps (.const "Iff" []) [.bvar 1, .bvar 0]
  let ctx3 : Context := .cdecl iffAB :: ctx2
  have hIffTy : HasType none E [] ctx2 iffAB .prop := by
    have hC : HasType none E [] ctx2 (.const "Iff" []) (.forallE .prop (.forallE .prop .prop)) :=
      .const (info := ⟨[], iffBlock.indType iffBlock.types[0], none⟩) rfl rfl (by simp)
    exact HasType.app (HasType.app hC (.bvar (i := 1) rfl)) (.bvar (i := 0) rfl)
  have hProj : HasType none E [] ctx3 (.proj "Iff" 0 (.bvar 0))
      (VExpr.arrow (.bvar 2) (.bvar 1)) :=
    .proj (block := iffBlock) (t := iffBlock.types[0]) (c := iffBlock.types[0].ctors[0])
      (us := []) (params := [.bvar 2, .bvar 1])
      rfl rfl (by simp) rfl (.bvar (i := 0) rfl) rfl rfl (Or.inr rfl)
  exact .lam (prop_ty E [] []) (.lam (prop_ty E [] _) (.lam hIffTy hProj))

/-- Primitive `Nat` literal typing and definitional reduction `1 ≡ Nat.succ 0 : Nat`. -/
theorem nat_lit_one_defeq :
    IsDefEq none E [] []
      (.lit (.natVal 1))
      (.app (.const "Nat.succ" []) (.const "Nat.zero" []))
      (.const "Nat" []) := by
  have hSucc : HasType none E [] [] (.const "Nat.succ" [])
      (.forallE (.const "Nat" []) (.const "Nat" [])) :=
    .const (info := ⟨[], natBlock.ctorType natBlock.types[0] natBlock.types[0].ctors[1], none⟩)
      rfl rfl (by simp)
  exact .trans
    (.nat_lit_succ rfl ⟨.succ .zero, trivial⟩)
    (.app_congr (.refl hSucc) (.nat_lit_zero rfl ⟨.succ .zero, trivial⟩))

/-! ### 4. Mechanically Verified Exploit Resistance -/

/-- The universe-polymorphic `Two.{u} : Sort u | c0 | c1` with `elimToType = true`
    (which would be unsound at `u := 0`) is mechanically REJECTED by `SubsingletonElimOK`! -/
def unsoundTwoPolyBlock : MutualInductiveSpec :=
  MutualInductiveSpec.single "TwoPoly" ["u"] [] [] (.param "u")
    [ { name := "TwoPoly.c0", fields := [], resultIndices := [] }
    , { name := "TwoPoly.c1", fields := [], resultIndices := [] } ]
    true

theorem unsoundTwoPoly_rejected : ¬ SubsingletonElimOK none E unsoundTwoPolyBlock := by
  intro h
  simp only [SubsingletonElimOK, unsoundTwoPolyBlock, MutualInductiveSpec.single] at h
  rcases h with hPos | hFalse
  · have h0 := hPos unsoundTwoPolyBlock.types[0] (by simp [unsoundTwoPolyBlock, MutualInductiveSpec.single]) (fun _ => 0)
    simp [unsoundTwoPolyBlock, MutualInductiveSpec.single, VLevel.eval] at h0
  · exact hFalse

end PreludeValidation
end ConLean
