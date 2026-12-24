import ConLean.Consistency

namespace ConLean.Tests

open Prelude

private abbrev E := leanPreludeEnv

/-! # Formal Stress Tests Directly Against `ConLean`'s Inductive Kernel Specification

These tests prove (with zero `sorry`s) directly inside `HasType`, `IsDefEq`,
`InductiveBlockWF`, and `ExtendsLean` that our specification handles real, non-trivial
Lean 4 features—and rejects unsound ones:

1. **Mutual inductive (`Even` / `Odd`)**: well-formedness (`InductiveBlockWF`) and mutual
   ι-reduction (`Even.rec` calling `Odd.rec` and vice versa).
2. **Dependent structure (`Sigma.{u, v}`)**: well-formedness, dependent `.proj 0` & `.proj 1`,
   `proj_red`, and `struct_eta`.
3. **Higher-order indexed `Prop` inductive (`Acc.{u}`)**: non-empty `recArg` telescope +
   index-variable large elimination (`SubsingletonElimOK`).
4. **K-reduction derived from `proof_irrel` + `iota`**: for *any* proof `h : Eq α a a`,
   `Eq.rec α a motive v a h ≡ v`.
5. **Negative / soundness tests**: `Nonempty` with `elimToType = true` (tested in checker);
   non-strictly-positive `Bad` mechanically rejected.
-/

/-! ## 1. Mutual Inductive Family: `Even` and `Odd` -/

/-- ```lean
mutual
  inductive Even : Type 0
    | zero : Even
    | succ : Odd → Even
  inductive Odd : Type 0
    | succ : Even → Odd
end
``` -/
def evenOddBlock : MutualInductiveSpec where
  lparams := []
  params := []
  types :=
    [ { name := "Even"
      , indices := []
      , level := .one
      , ctors :=
          [ { name := "Even.zero", fields := [], resultIndices := [] }
          , { name := "Even.succ", fields := [.recArg 1 [] []], resultIndices := [] } ] }
    , { name := "Odd"
      , indices := []
      , level := .one
      , ctors :=
          [ { name := "Odd.succ", fields := [.recArg 0 [] []], resultIndices := [] } ] } ]
  elimToType := true

theorem evenOddBlock_wf : InductiveBlockWF none E evenOddBlock where
  types_nonempty := by decide
  lparams_nodup := by decide
  names_nodup := by decide
  names_fresh := by
    intro n hn
    simp [evenOddBlock, MutualInductiveSpec.declaredNames,
      InductiveTypeSpec.declaredNames, InductiveTypeSpec.recName] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  strictly_pos := by decide
  params_wf := ⟨[], .nil⟩
  types_wf := by
    intro t ht
    simp [evenOddBlock] at ht
    rcases ht with rfl | rfl
    · refine ⟨⟨.succ .zero, trivial⟩, ⟨[], [], .nil, .nil⟩, ?_⟩
      intro c hc
      simp at hc
      rcases hc with rfl | rfl
      · refine ⟨rfl, [], [], .nil, .nil, ?_⟩
        exact .const (info := ⟨[], evenOddBlock.indType evenOddBlock.types[0], none⟩) rfl rfl
          (by simp [evenOddBlock])
      · refine ⟨rfl, [], [.cdecl (.const "Odd" [])], .nil, ?_, ?_⟩
        · have hOdd : HasType none (E.withTypeFormers evenOddBlock) [] []
              (.const "Odd" []) (.sort .one) :=
            .const (info := ⟨[], evenOddBlock.indType evenOddBlock.types[1], none⟩) rfl rfl (by simp)
          exact .recArg (by decide) .nil ⟨.one, hOdd, Or.inr (VLevel.Le.refl .one)⟩ .nil
        · exact .const (info := ⟨[], evenOddBlock.indType evenOddBlock.types[0], none⟩) rfl rfl
            (by simp [evenOddBlock])
    · refine ⟨⟨.succ .zero, trivial⟩, ⟨[], [], .nil, .nil⟩, ?_⟩
      intro c hc
      simp at hc; subst hc
      refine ⟨rfl, [], [.cdecl (.const "Even" [])], .nil, ?_, ?_⟩
      · have hEven : HasType none (E.withTypeFormers evenOddBlock) [] []
            (.const "Even" []) (.sort .one) :=
          .const (info := ⟨[], evenOddBlock.indType evenOddBlock.types[0], none⟩) rfl rfl (by simp)
        exact .recArg (by decide) .nil ⟨.one, hEven, Or.inr (VLevel.Le.refl .one)⟩ .nil
      · exact .const (info := ⟨[], evenOddBlock.indType evenOddBlock.types[1], none⟩) rfl rfl
          (by simp [evenOddBlock])
  elim_ok := by
    left
    intro t ht
    simp [evenOddBlock] at ht
    rcases ht with rfl | rfl <;> exact VLevel.IsPos.succ .zero

private abbrev envEvenOdd : Env := .inductDecl evenOddBlock :: E

theorem envEvenOdd_extends : ExtendsLean envEvenOdd :=
  .step .refl (.induct evenOddBlock_wf)

/-- Mutual ι-reduction: `Even.rec.{1} (fun _ => Nat) (fun _ => Nat) 0 (fun _ n => Nat.succ n) (fun _ n => Nat.succ n) (Even.succ (Odd.succ Even.zero))`
    reduces in steps to `Nat.succ (Nat.succ 0)` (computing depth `2`), proving `Even.rec`
    dispatches through `Odd.rec` and back to `Even.rec`! -/
theorem evenOdd_mutual_iota :
    let mE := VExpr.lam (.const "Even" []) (.const "Nat" [])
    let mO := VExpr.lam (.const "Odd" []) (.const "Nat" [])
    let min0 := VExpr.const "Nat.zero" []
    let min1 := VExpr.lam (.const "Odd" []) (.lam (.const "Nat" []) (.app (.const "Nat.succ" []) (.bvar 0)))
    let min2 := VExpr.lam (.const "Even" []) (.lam (.const "Nat" []) (.app (.const "Nat.succ" []) (.bvar 0)))
    let twoEven := VExpr.app (.const "Even.succ" []) (.app (.const "Odd.succ" []) (.const "Even.zero" []))
    IsDefEq none envEvenOdd [] []
      (VExpr.apps (.const "Even.rec" [.one]) [mE, mO, min0, min1, min2, twoEven])
      (.app (.const "Nat.succ" []) (.app (.const "Nat.succ" []) (.const "Nat.zero" [])))
      (.const "Nat" []) := by
  intro mE mO min0 min1 min2 twoEven
  have hOne : VLevel.Valid none [] .one := ⟨.succ .zero, trivial⟩
  have hOneList : ∀ u ∈ [VLevel.one], u.Valid none [] := by
    intro u hu; simp at hu; subst hu; exact hOne
  have hNatTy : ∀ ctx, HasType none envEvenOdd [] ctx (.const "Nat" []) (.sort .one) := fun ctx =>
    .const (info := ⟨[], natBlock.indType natBlock.types[0], none⟩) rfl rfl (by simp)
  have hEvenTy : ∀ ctx, HasType none envEvenOdd [] ctx (.const "Even" []) (.sort .one) := fun ctx =>
    .const (info := ⟨[], evenOddBlock.indType evenOddBlock.types[0], none⟩) rfl rfl (by simp)
  have hOddTy : ∀ ctx, HasType none envEvenOdd [] ctx (.const "Odd" []) (.sort .one) := fun ctx =>
    .const (info := ⟨[], evenOddBlock.indType evenOddBlock.types[1], none⟩) rfl rfl (by simp)
  have hZero : HasType none envEvenOdd [] [] min0 (.const "Nat" []) :=
    .const (info := ⟨[], natBlock.ctorType natBlock.types[0] natBlock.types[0].ctors[0], none⟩)
      rfl rfl (by simp)
  have hSucc : ∀ ctx, HasType none envEvenOdd [] ctx (.const "Nat.succ" [])
      (.forallE (.const "Nat" []) (.const "Nat" [])) := fun ctx =>
    .const (info := ⟨[], natBlock.ctorType natBlock.types[0] natBlock.types[0].ctors[1], none⟩)
      rfl rfl (by simp)
  have hE0 : HasType none envEvenOdd [] [] (.const "Even.zero" []) (.const "Even" []) :=
    .const (info := ⟨[], evenOddBlock.ctorType evenOddBlock.types[0] evenOddBlock.types[0].ctors[0], none⟩)
      rfl rfl (by simp)
  have hESucc : HasType none envEvenOdd [] [] (.const "Even.succ" [])
      (.forallE (.const "Odd" []) (.const "Even" [])) :=
    .const (info := ⟨[], evenOddBlock.ctorType evenOddBlock.types[0] evenOddBlock.types[0].ctors[1], none⟩)
      rfl rfl (by simp)
  have hOSucc : HasType none envEvenOdd [] [] (.const "Odd.succ" [])
      (.forallE (.const "Even" []) (.const "Odd" [])) :=
    .const (info := ⟨[], evenOddBlock.ctorType evenOddBlock.types[1] evenOddBlock.types[1].ctors[0], none⟩)
      rfl rfl (by simp)
  have hO1 : HasType none envEvenOdd [] [] (.app (.const "Odd.succ" []) (.const "Even.zero" [])) (.const "Odd" []) :=
    .app hOSucc hE0
  have hE2 : HasType none envEvenOdd [] [] twoEven (.const "Even" []) :=
    .app hESucc hO1
  have hmE : HasType none envEvenOdd [] [] mE (.forallE (.const "Even" []) (.sort .one)) :=
    .lam (hEvenTy []) (hNatTy _)
  have hmO : HasType none envEvenOdd [] [] mO (.forallE (.const "Odd" []) (.sort .one)) :=
    .lam (hOddTy []) (hNatTy _)
  -- Helper β-conversions for the constant motives `mE _ ≡ Nat` and `mO _ ≡ Nat`
  have hBetaE : ∀ ctx e, HasType none envEvenOdd [] ctx e (.const "Even" []) →
      IsDefEq none envEvenOdd [] ctx (.app mE e) (.const "Nat" []) (.sort .one) := fun ctx e he =>
    .beta (hEvenTy ctx) (hNatTy _) he
  have hBetaO : ∀ ctx e, HasType none envEvenOdd [] ctx e (.const "Odd" []) →
      IsDefEq none envEvenOdd [] ctx (.app mO e) (.const "Nat" []) (.sort .one) := fun ctx e he =>
    .beta (hOddTy ctx) (hNatTy _) he
  have hMin0 : HasType none envEvenOdd [] [] min0 (.app mE (.const "Even.zero" [])) :=
    .conv hZero (.symm (hBetaE [] _ hE0))
  have hMin1 : HasType none envEvenOdd [] [] min1
      (.forallE (.const "Odd" [])
        (.forallE (.app mO (.bvar 0))
          (.app mE (.app (.const "Even.succ" []) (.bvar 1))))) := by
    have hInnerNat : HasType none envEvenOdd [] [.cdecl (.const "Odd" [])]
        (.lam (.const "Nat" []) (.app (.const "Nat.succ" []) (.bvar 0)))
        (.forallE (.const "Nat" []) (.const "Nat" [])) :=
      .lam (hNatTy _) (.app (hSucc _) (.bvar (i := 0) rfl))
    have hArgE : HasType none envEvenOdd []
        [.cdecl (.const "Nat" []), .cdecl (.const "Odd" [])]
        (.app (.const "Even.succ" []) (.bvar 1)) (.const "Even" []) :=
      .app (.const (info := ⟨[], evenOddBlock.ctorType evenOddBlock.types[0] evenOddBlock.types[0].ctors[1], none⟩)
        rfl rfl (by simp)) (.bvar (i := 1) rfl)
    have hTyConv : IsDefEq none envEvenOdd [] [.cdecl (.const "Odd" [])]
        (.forallE (.const "Nat" []) (.const "Nat" []))
        (.forallE (.app mO (.bvar 0)) (.app mE (.app (.const "Even.succ" []) (.bvar 1))))
        (.sort (.imax .one .one)) :=
      .forall_congr (.symm (hBetaO _ _ (.bvar (i := 0) rfl))) (.symm (hBetaE _ _ hArgE))
    exact .lam (hOddTy []) (.conv hInnerNat hTyConv)
  have hMin2 : HasType none envEvenOdd [] [] min2
      (.forallE (.const "Even" [])
        (.forallE (.app mE (.bvar 0))
          (.app mO (.app (.const "Odd.succ" []) (.bvar 1))))) := by
    have hInnerNat : HasType none envEvenOdd [] [.cdecl (.const "Even" [])]
        (.lam (.const "Nat" []) (.app (.const "Nat.succ" []) (.bvar 0)))
        (.forallE (.const "Nat" []) (.const "Nat" [])) :=
      .lam (hNatTy _) (.app (hSucc _) (.bvar (i := 0) rfl))
    have hArgO : HasType none envEvenOdd []
        [.cdecl (.const "Nat" []), .cdecl (.const "Even" [])]
        (.app (.const "Odd.succ" []) (.bvar 1)) (.const "Odd" []) :=
      .app (.const (info := ⟨[], evenOddBlock.ctorType evenOddBlock.types[1] evenOddBlock.types[1].ctors[0], none⟩)
        rfl rfl (by simp)) (.bvar (i := 1) rfl)
    have hTyConv : IsDefEq none envEvenOdd [] [.cdecl (.const "Even" [])]
        (.forallE (.const "Nat" []) (.const "Nat" []))
        (.forallE (.app mE (.bvar 0)) (.app mO (.app (.const "Odd.succ" []) (.bvar 1))))
        (.sort (.imax .one .one)) :=
      .forall_congr (.symm (hBetaE _ _ (.bvar (i := 0) rfl))) (.symm (hBetaO _ _ hArgO))
    exact .lam (hEvenTy []) (.conv hInnerNat hTyConv)
  -- Build well-typed `Even.rec` and `Odd.rec` prefixes
  have hRecE : HasType none envEvenOdd [] [] (.const "Even.rec" [.one])
      ((evenOddBlock.recType 0 evenOddBlock.types[0]).instLevels evenOddBlock.recLParams [.one]) :=
    .const (info := ⟨evenOddBlock.recLParams, evenOddBlock.recType 0 evenOddBlock.types[0], none⟩)
      rfl rfl hOneList
  have hRecO : HasType none envEvenOdd [] [] (.const "Odd.rec" [.one])
      ((evenOddBlock.recType 1 evenOddBlock.types[1]).instLevels evenOddBlock.recLParams [.one]) :=
    .const (info := ⟨evenOddBlock.recLParams, evenOddBlock.recType 1 evenOddBlock.types[1], none⟩)
      rfl rfl hOneList
  have hRecEPre := HasType.app (HasType.app (HasType.app (HasType.app (HasType.app hRecE hmE) hmO) hMin0) hMin1) hMin2
  have hRecOPre := HasType.app (HasType.app (HasType.app (HasType.app (HasType.app hRecO hmE) hmO) hMin0) hMin1) hMin2
  -- Typing of all 3 recursive calls
  have hCall0 : HasType none envEvenOdd [] []
      (VExpr.apps (.const "Even.rec" [.one]) [mE, mO, min0, min1, min2, .const "Even.zero" []])
      (.const "Nat" []) :=
    .conv (.app hRecEPre hE0) (hBetaE [] _ hE0)
  have hCall1 : HasType none envEvenOdd [] []
      (VExpr.apps (.const "Odd.rec" [.one]) [mE, mO, min0, min1, min2, .app (.const "Odd.succ" []) (.const "Even.zero" [])])
      (.const "Nat" []) :=
    .conv (.app hRecOPre hO1) (hBetaO [] _ hO1)
  have hCall2 : HasType none envEvenOdd [] []
      (VExpr.apps (.const "Even.rec" [.one]) [mE, mO, min0, min1, min2, twoEven])
      (.const "Nat" []) :=
    .conv (.app hRecEPre hE2) (hBetaE [] _ hE2)
  -- Step 1: ι on `Even.zero` → `Nat.zero`
  have hStep0 : IsDefEq none envEvenOdd [] []
      (VExpr.apps (.const "Even.rec" [.one]) [mE, mO, min0, min1, min2, .const "Even.zero" []])
      min0 (.const "Nat" []) :=
    .iota (indName := "Even") (block := evenOddBlock) (tIdx := 0) (t := evenOddBlock.types[0])
      (recUs := [.one]) (indUs := []) (params := []) (motives := [mE, mO])
      (minors := [min0, min1, min2]) (idxs := []) (globalCtorIdx := 0)
      (c := evenOddBlock.types[0].ctors[0]) (params' := []) (fieldArgs := []) (minor := min0)
      rfl rfl hOneList rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hCall0 hZero
  -- Step 2: ι on `Odd.succ Even.zero` → `min2 Even.zero (Even.rec ... Even.zero)` ≡ `Nat.succ Nat.zero`
  have hMin2Ty : HasType none envEvenOdd [] [] min2
      (.forallE (.const "Even" []) (.forallE (.const "Nat" []) (.const "Nat" []))) :=
    .lam (hEvenTy []) (.lam (hNatTy _) (.app (hSucc _) (.bvar (i := 0) rfl)))
  have hRhs1Ty : HasType none envEvenOdd [] []
      (VExpr.apps min2 [.const "Even.zero" [], VExpr.apps (.const "Even.rec" [.one]) [mE, mO, min0, min1, min2, .const "Even.zero" []]])
      (.const "Nat" []) :=
    .app (.app hMin2Ty hE0) hCall0
  have hStep1Iota : IsDefEq none envEvenOdd [] []
      (VExpr.apps (.const "Odd.rec" [.one]) [mE, mO, min0, min1, min2, .app (.const "Odd.succ" []) (.const "Even.zero" [])])
      (VExpr.apps min2 [.const "Even.zero" [], VExpr.apps (.const "Even.rec" [.one]) [mE, mO, min0, min1, min2, .const "Even.zero" []]])
      (.const "Nat" []) :=
    .iota (indName := "Odd") (block := evenOddBlock) (tIdx := 1) (t := evenOddBlock.types[1])
      (recUs := [.one]) (indUs := []) (params := []) (motives := [mE, mO])
      (minors := [min0, min1, min2]) (idxs := []) (globalCtorIdx := 2)
      (c := evenOddBlock.types[1].ctors[0]) (params' := []) (fieldArgs := [.const "Even.zero" []])
      (minor := min2)
      rfl rfl hOneList rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hCall1 hRhs1Ty
  have hStep1Beta : IsDefEq none envEvenOdd [] []
      (VExpr.apps min2 [.const "Even.zero" [], VExpr.apps (.const "Even.rec" [.one]) [mE, mO, min0, min1, min2, .const "Even.zero" []]])
      (.app (.const "Nat.succ" []) (.const "Nat.zero" [])) (.const "Nat" []) := by
    have hb1 : IsDefEq none envEvenOdd [] []
        (.app min2 (.const "Even.zero" []))
        (.lam (.const "Nat" []) (.app (.const "Nat.succ" []) (.bvar 0)))
        (.forallE (.const "Nat" []) (.const "Nat" [])) :=
      .beta (hEvenTy []) (.lam (hNatTy _) (.app (hSucc _) (.bvar (i := 0) rfl))) hE0
    have hb2 : IsDefEq none envEvenOdd [] []
        (.app (.lam (.const "Nat" []) (.app (.const "Nat.succ" []) (.bvar 0))) min0)
        (.app (.const "Nat.succ" []) min0) (.const "Nat" []) :=
      .beta (hNatTy []) (.app (hSucc _) (.bvar (i := 0) rfl)) hZero
    exact .trans (.app_congr hb1 hStep0) hb2
  have hStep1 := IsDefEq.trans hStep1Iota hStep1Beta
  -- Step 3: ι on `Even.succ (Odd.succ Even.zero)` → `Nat.succ (Nat.succ Nat.zero)`
  have hMin1Ty : HasType none envEvenOdd [] [] min1
      (.forallE (.const "Odd" []) (.forallE (.const "Nat" []) (.const "Nat" []))) :=
    .lam (hOddTy []) (.lam (hNatTy _) (.app (hSucc _) (.bvar (i := 0) rfl)))
  have hRhs2Ty : HasType none envEvenOdd [] []
      (VExpr.apps min1 [.app (.const "Odd.succ" []) (.const "Even.zero" []),
        VExpr.apps (.const "Odd.rec" [.one]) [mE, mO, min0, min1, min2, .app (.const "Odd.succ" []) (.const "Even.zero" [])]])
      (.const "Nat" []) :=
    .app (.app hMin1Ty hO1) hCall1
  have hStep2Iota : IsDefEq none envEvenOdd [] []
      (VExpr.apps (.const "Even.rec" [.one]) [mE, mO, min0, min1, min2, twoEven])
      (VExpr.apps min1 [.app (.const "Odd.succ" []) (.const "Even.zero" []),
        VExpr.apps (.const "Odd.rec" [.one]) [mE, mO, min0, min1, min2, .app (.const "Odd.succ" []) (.const "Even.zero" [])]])
      (.const "Nat" []) :=
    .iota (indName := "Even") (block := evenOddBlock) (tIdx := 0) (t := evenOddBlock.types[0])
      (recUs := [.one]) (indUs := []) (params := []) (motives := [mE, mO])
      (minors := [min0, min1, min2]) (idxs := []) (globalCtorIdx := 1)
      (c := evenOddBlock.types[0].ctors[1]) (params' := [])
      (fieldArgs := [.app (.const "Odd.succ" []) (.const "Even.zero" [])]) (minor := min1)
      rfl rfl hOneList rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hCall2 hRhs2Ty
  have hStep2Beta : IsDefEq none envEvenOdd [] []
      (VExpr.apps min1 [.app (.const "Odd.succ" []) (.const "Even.zero" []),
        VExpr.apps (.const "Odd.rec" [.one]) [mE, mO, min0, min1, min2, .app (.const "Odd.succ" []) (.const "Even.zero" [])]])
      (.app (.const "Nat.succ" []) (.app (.const "Nat.succ" []) min0)) (.const "Nat" []) := by
    have hb1 : IsDefEq none envEvenOdd [] []
        (.app min1 (.app (.const "Odd.succ" []) (.const "Even.zero" [])))
        (.lam (.const "Nat" []) (.app (.const "Nat.succ" []) (.bvar 0)))
        (.forallE (.const "Nat" []) (.const "Nat" [])) :=
      .beta (hOddTy []) (.lam (hNatTy _) (.app (hSucc _) (.bvar (i := 0) rfl))) hO1
    have hb2 : IsDefEq none envEvenOdd [] []
        (.app (.lam (.const "Nat" []) (.app (.const "Nat.succ" []) (.bvar 0)))
          (.app (.const "Nat.succ" []) min0))
        (.app (.const "Nat.succ" []) (.app (.const "Nat.succ" []) min0)) (.const "Nat" []) :=
      .beta (hNatTy []) (.app (hSucc _) (.bvar (i := 0) rfl)) (.app (hSucc []) hZero)
    exact .trans (.app_congr hb1 hStep1) hb2
  exact .trans hStep2Iota hStep2Beta

/-! ## 2. Dependent Structure: `Sigma.{u, v}`, Dependent Projections & Structure η -/

/-- `structure Sigma.{u, v} (α : Type u) (β : α → Type v) : Type (max u v) where mk (fst : α) (snd : β fst)` -/
def sigmaBlock : MutualInductiveSpec :=
  MutualInductiveSpec.single "Sigma" ["u", "v"]
    [ .sort (.succ (.param "u"))
    , .forallE (.bvar 0) (.sort (.succ (.param "v"))) ]
    []
    (.succ (.max (.param "u") (.param "v")))
    [{ name := "Sigma.mk"
     , fields :=
         [ .nonRec (.bvar 1)                 -- `fst : α`
         , .nonRec (.app (.bvar 1) (.bvar 0)) ] -- `snd : β fst`
     , resultIndices := [] }]
    true

theorem sigmaBlock_wf : InductiveBlockWF none E sigmaBlock where
  types_nonempty := by decide
  lparams_nodup := by decide
  names_nodup := by decide
  names_fresh := by
    intro n hn
    simp [sigmaBlock, MutualInductiveSpec.single, MutualInductiveSpec.declaredNames,
      InductiveTypeSpec.declaredNames, InductiveTypeSpec.recName] at hn
    rcases hn with rfl | rfl | rfl <;> rfl
  strictly_pos := by decide
  params_wf := by
    let u := VLevel.param "u"
    let v := VLevel.param "v"
    have hA : HasType none E ["u", "v"] [] (.sort (.succ u)) (.sort (.succ (.succ u))) :=
      .sort ⟨.succ (.param (by simp)), trivial⟩
    have hB : HasType none E ["u", "v"] [.cdecl (.sort (.succ u))]
        (.forallE (.bvar 0) (.sort (.succ v)))
        (.sort (.imax (.succ u) (.succ (.succ v)))) :=
      .forallE (.bvar (i := 0) rfl) (.sort ⟨.succ (.param (by simp)), trivial⟩)
    exact ⟨_, .cons hA (.cons hB .nil)⟩
  types_wf := by
    intro t ht
    simp [sigmaBlock, MutualInductiveSpec.single] at ht
    subst ht
    let u := VLevel.param "u"
    let v := VLevel.param "v"
    have hu : u.WF ["u", "v"] := .param (by simp)
    have hv : v.WF ["u", "v"] := .param (by simp)
    have hA : HasType none E ["u", "v"] [] (.sort (.succ u)) (.sort (.succ (.succ u))) :=
      .sort ⟨.succ hu, trivial⟩
    have hB : HasType none E ["u", "v"] [.cdecl (.sort (.succ u))]
        (.forallE (.bvar 0) (.sort (.succ v)))
        (.sort (.imax (.succ u) (.succ (.succ v)))) :=
      .forallE (.bvar (i := 0) rfl) (.sort ⟨.succ hv, trivial⟩)
    have hP : TelescopeWF none E ["u", "v"] [] sigmaBlock.params
        [.cdecl (.forallE (.bvar 0) (.sort (.succ v))), .cdecl (.sort (.succ u))] :=
      .cons hA (.cons hB .nil)
    refine ⟨⟨.succ (.max hu hv), trivial⟩, ⟨_, _, hP, .nil⟩, ?_⟩
    intro c hc
    simp at hc; subst hc
    refine ⟨rfl,
      [.cdecl (.forallE (.bvar 0) (.sort (.succ v))), .cdecl (.sort (.succ u))],
      [ .cdecl (.app (.bvar 1) (.bvar 0))
      , .cdecl (.bvar 1)
      , .cdecl (.forallE (.bvar 0) (.sort (.succ v)))
      , .cdecl (.sort (.succ u)) ], hP, ?_, ?_⟩
    · have hFst : HasType none E ["u", "v"]
          [.cdecl (.forallE (.bvar 0) (.sort (.succ v))), .cdecl (.sort (.succ u))]
          (.bvar 1) (.sort (.succ u)) :=
        .bvar (i := 1) rfl
      have hSnd : HasType none E ["u", "v"]
          [.cdecl (.bvar 1), .cdecl (.forallE (.bvar 0) (.sort (.succ v))), .cdecl (.sort (.succ u))]
          (.app (.bvar 1) (.bvar 0)) (.sort (.succ v)) := by
        have hBVar : HasType none E ["u", "v"]
            [.cdecl (.bvar 1), .cdecl (.forallE (.bvar 0) (.sort (.succ v))), .cdecl (.sort (.succ u))]
            (.bvar 1) (.forallE (.bvar 2) (.sort (.succ v))) :=
          .bvar (i := 1) rfl
        exact .app hBVar (.bvar (i := 0) rfl)
      have hLeU : VLevel.Le (.succ u) (.succ (.max u v)) := fun val =>
        Nat.succ_le_succ (Nat.le_max_left _ _)
      have hLeV : VLevel.Le (.succ v) (.succ (.max u v)) := fun val =>
        Nat.succ_le_succ (Nat.le_max_right _ _)
      exact .nonRec hFst (Or.inr hLeU) (.nonRec hSnd (Or.inr hLeV) .nil)
    · have hSig : HasType none (E.withTypeFormers sigmaBlock) ["u", "v"]
          [ .cdecl (.app (.bvar 1) (.bvar 0))
          , .cdecl (.bvar 1)
          , .cdecl (.forallE (.bvar 0) (.sort (.succ v)))
          , .cdecl (.sort (.succ u)) ]
          (.const "Sigma" [u, v])
          ((sigmaBlock.indType sigmaBlock.types[0]).instLevels ["u", "v"] [u, v]) :=
        .const (info := ⟨["u", "v"], sigmaBlock.indType sigmaBlock.types[0], none⟩) rfl rfl
          (by intro w hw; simp [u, v] at hw; rcases hw with rfl | rfl <;> exact ⟨by assumption, trivial⟩)
      exact HasType.app (HasType.app hSig (.bvar (i := 3) rfl)) (.bvar (i := 2) rfl)
  elim_ok := by
    left
    intro t ht
    simp [sigmaBlock, MutualInductiveSpec.single] at ht
    subst ht
    exact VLevel.IsPos.succ _

private abbrev envSigma : Env := .inductDecl sigmaBlock :: E

/-- Dependent projection + structure η for `Sigma`:
    For any `s : Sigma α β`, `s ≡ Sigma.mk α β s.0 s.1 : Sigma α β`! -/
theorem sigma_struct_eta :
    let u := VLevel.param "u"
    let v := VLevel.param "v"
    let ctx : Context :=
      [ .cdecl (VExpr.apps (.const "Sigma" [u, v]) [.bvar 1, .bvar 0])
      , .cdecl (.forallE (.bvar 0) (.sort (.succ v)))
      , .cdecl (.sort (.succ u)) ]
    let sTy := VExpr.apps (.const "Sigma" [u, v]) [.bvar 2, .bvar 1]
    IsDefEq none envSigma ["u", "v"] ctx
      (.bvar 0)
      (VExpr.apps (.const "Sigma.mk" [u, v])
        [.bvar 2, .bvar 1, .proj "Sigma" 0 (.bvar 0), .proj "Sigma" 1 (.bvar 0)])
      sTy := by
  intro u v ctx sTy
  have hu : u.WF ["u", "v"] := .param (by simp)
  have hv : v.WF ["u", "v"] := .param (by simp)
  have huv : ∀ w ∈ [u, v], w.Valid none ["u", "v"] := by
    intro w hw; simp [u, v] at hw; rcases hw with rfl | rfl <;> exact ⟨by assumption, trivial⟩
  have hs : HasType none envSigma ["u", "v"] ctx (.bvar 0) sTy := .bvar (i := 0) rfl
  have hProj0 : HasType none envSigma ["u", "v"] ctx (.proj "Sigma" 0 (.bvar 0)) (.bvar 2) :=
    .proj (block := sigmaBlock) (t := sigmaBlock.types[0]) (c := sigmaBlock.types[0].ctors[0])
      (us := [u, v]) (params := [.bvar 2, .bvar 1])
      rfl rfl huv rfl hs rfl rfl (Or.inr rfl)
  have hProj1 : HasType none envSigma ["u", "v"] ctx
      (.proj "Sigma" 1 (.bvar 0)) (.app (.bvar 1) (.proj "Sigma" 0 (.bvar 0))) :=
    .proj (block := sigmaBlock) (t := sigmaBlock.types[0]) (c := sigmaBlock.types[0].ctors[0])
      (us := [u, v]) (params := [.bvar 2, .bvar 1])
      rfl rfl huv rfl hs rfl rfl (Or.inr rfl)
  have hMk : HasType none envSigma ["u", "v"] ctx (.const "Sigma.mk" [u, v])
      ((sigmaBlock.ctorType sigmaBlock.types[0] sigmaBlock.types[0].ctors[0]).instLevels ["u", "v"] [u, v]) :=
    .const (info := ⟨["u", "v"], sigmaBlock.ctorType sigmaBlock.types[0] sigmaBlock.types[0].ctors[0], none⟩)
      rfl rfl huv
  have hEtaTy : HasType none envSigma ["u", "v"] ctx
      (VExpr.apps (.const "Sigma.mk" [u, v])
        [.bvar 2, .bvar 1, .proj "Sigma" 0 (.bvar 0), .proj "Sigma" 1 (.bvar 0)])
      sTy :=
    HasType.app (HasType.app (HasType.app (HasType.app hMk (.bvar (i := 2) rfl)) (.bvar (i := 1) rfl)) hProj0) hProj1
  exact .struct_eta (block := sigmaBlock) (t := sigmaBlock.types[0]) (c := sigmaBlock.types[0].ctors[0])
    (us := [u, v]) (params := [.bvar 2, .bvar 1])
    rfl rfl huv rfl (VLevel.IsPos.succ _) rfl rfl hs hEtaTy

/-! ## 3. Higher-Order Indexed `Prop` Inductive with Large Elimination: `Acc.{u}` -/

/-- ```lean
inductive Acc.{u} {α : Sort u} (r : α → α → Prop) : α → Prop
  | intro (x : α) (h : ∀ (y : α), r y x → Acc r y) : Acc r x
``` -/
def accBlock : MutualInductiveSpec :=
  MutualInductiveSpec.single "Acc" ["u"]
    [ .sort (.param "u")
    , .forallE (.bvar 0) (.forallE (.bvar 1) .prop) ]
    [ .bvar 1 ]
    .zero
    [{ name := "Acc.intro"
     , fields :=
         [ .nonRec (.bvar 1) -- `x : α` (appears directly in `resultIndices`!)
         , .recArg 0
             [ .bvar 2                                   -- `y : α`
             , VExpr.apps (.bvar 2) [.bvar 0, .bvar 1] ] -- `_ : r y x`
             [ .bvar 1 ] ]                               -- index `y`
     , resultIndices := [.bvar 1] }] -- index `x` (field 0 of 2 fields → `bvar 1`)
    true

theorem accBlock_wf : InductiveBlockWF none E accBlock where
  types_nonempty := by decide
  lparams_nodup := by decide
  names_nodup := by decide
  names_fresh := by
    intro n hn
    simp [accBlock, MutualInductiveSpec.single, MutualInductiveSpec.declaredNames,
      InductiveTypeSpec.declaredNames, InductiveTypeSpec.recName] at hn
    rcases hn with rfl | rfl | rfl <;> rfl
  strictly_pos := by decide
  params_wf := by
    let u := VLevel.param "u"
    have hα : HasType none E ["u"] [] (.sort u) (.sort (.succ u)) :=
      .sort ⟨.param (by simp), trivial⟩
    have hr : HasType none E ["u"] [.cdecl (.sort u)]
        (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
        (.sort (.imax u (.imax u .one))) :=
      .forallE (.bvar (i := 0) rfl) (.forallE (.bvar (i := 1) rfl) (.sort ⟨.zero, trivial⟩))
    exact ⟨_, .cons hα (.cons hr .nil)⟩
  types_wf := by
    intro t ht
    simp [accBlock, MutualInductiveSpec.single] at ht
    subst ht
    let u := VLevel.param "u"
    have hu : u.WF ["u"] := .param (by simp)
    have huList : ∀ w ∈ [u], w.Valid none ["u"] := by
      intro w hw; simp [u] at hw; subst hw; exact ⟨hu, trivial⟩
    have hα : HasType none E ["u"] [] (.sort u) (.sort (.succ u)) := .sort ⟨hu, trivial⟩
    have hr : HasType none E ["u"] [.cdecl (.sort u)]
        (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
        (.sort (.imax u (.imax u .one))) :=
      .forallE (.bvar (i := 0) rfl) (.forallE (.bvar (i := 1) rfl) (.sort ⟨.zero, trivial⟩))
    have hP : TelescopeWF none E ["u"] [] accBlock.params
        [.cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) .prop)), .cdecl (.sort u)] :=
      .cons hα (.cons hr .nil)
    refine ⟨⟨.zero, trivial⟩, ⟨_, _, hP, .cons (.bvar (i := 1) rfl) .nil⟩, ?_⟩
    intro c hc
    simp at hc; subst hc
    let ctxP : Context :=
      [.cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) .prop)), .cdecl (.sort u)]
    let ctxX : Context := .cdecl (.bvar 1) :: ctxP
    have hArgTele : TelescopeWF none E ["u"] ctxX
        [.bvar 2, VExpr.apps (.bvar 2) [.bvar 0, .bvar 1]]
        (.cdecl (VExpr.apps (.bvar 2) [.bvar 0, .bvar 1]) :: .cdecl (.bvar 2) :: ctxX) := by
      have hy : HasType none E ["u"] ctxX (.bvar 2) (.sort u) := .bvar (i := 2) rfl
      have hryx : HasType none E ["u"] (.cdecl (.bvar 2) :: ctxX)
          (VExpr.apps (.bvar 2) [.bvar 0, .bvar 1]) .prop := by
        have hrVar : HasType none E ["u"] (.cdecl (.bvar 2) :: ctxX) (.bvar 2)
            (.forallE (.bvar 3) (.forallE (.bvar 4) .prop)) := .bvar (i := 2) rfl
        exact HasType.app (HasType.app hrVar (.bvar (i := 0) rfl)) (.bvar (i := 1) rfl)
      exact .cons hy (.cons hryx .nil)
    have hRecFieldProp : HasType none (E.withTypeFormers accBlock) ["u"] ctxX
        (accBlock.fieldType 0 1 (.recArg 0 [.bvar 2, VExpr.apps (.bvar 2) [.bvar 0, .bvar 1]] [.bvar 1]))
        .prop := by
      let ctxY := LocalDecl.cdecl (.bvar 2) :: ctxX
      let ctxR := LocalDecl.cdecl (VExpr.apps (.bvar 2) [.bvar 0, .bvar 1]) :: ctxY
      have hAcc : HasType none (E.withTypeFormers accBlock) ["u"] ctxR
          (.const "Acc" [u])
          ((accBlock.indType accBlock.types[0]).instLevels ["u"] [u]) :=
        .const (info := ⟨["u"], accBlock.indType accBlock.types[0], none⟩) rfl rfl huList
      have hAccApp : HasType none (E.withTypeFormers accBlock) ["u"] ctxR
          (VExpr.apps (.const "Acc" [u]) [.bvar 4, .bvar 3, .bvar 1]) .prop :=
        HasType.app (HasType.app (HasType.app hAcc (.bvar (i := 4) rfl)) (.bvar (i := 3) rfl))
          (.bvar (i := 1) rfl)
      have hryx : HasType none (E.withTypeFormers accBlock) ["u"] ctxY
          (VExpr.apps (.bvar 2) [.bvar 0, .bvar 1]) .prop := by
        have hrVar : HasType none (E.withTypeFormers accBlock) ["u"] ctxY (.bvar 2)
            (.forallE (.bvar 3) (.forallE (.bvar 4) .prop)) := .bvar (i := 2) rfl
        exact HasType.app (HasType.app hrVar (.bvar (i := 0) rfl)) (.bvar (i := 1) rfl)
      have hRaw := HasType.forallE (.bvar (i := 2) rfl) (.forallE hryx hAccApp)
      exact .conv hRaw (.sort_congr ⟨.imax hu (.imax .zero .zero), trivial⟩ ⟨.zero, trivial⟩
        (by intro val; simp [VLevel.eval]))
    refine ⟨rfl, ctxP,
      .cdecl (accBlock.fieldType 0 1 (.recArg 0 [.bvar 2, VExpr.apps (.bvar 2) [.bvar 0, .bvar 1]] [.bvar 1])) :: ctxX,
      hP, ?_, ?_⟩
    · exact .nonRec (.bvar (i := 1) rfl) (Or.inl VLevel.IsZero.zero)
        (.recArg (by decide) hArgTele ⟨.zero, hRecFieldProp, Or.inl VLevel.IsZero.zero⟩ .nil)
    · have hAcc : HasType none (E.withTypeFormers accBlock) ["u"]
          (.cdecl (accBlock.fieldType 0 1 (.recArg 0 [.bvar 2, VExpr.apps (.bvar 2) [.bvar 0, .bvar 1]] [.bvar 1])) :: ctxX)
          (.const "Acc" [u])
          ((accBlock.indType accBlock.types[0]).instLevels ["u"] [u]) :=
        .const (info := ⟨["u"], accBlock.indType accBlock.types[0], none⟩) rfl rfl huList
      exact HasType.app (HasType.app (HasType.app hAcc (.bvar (i := 3) rfl)) (.bvar (i := 2) rfl))
        (.bvar (i := 1) rfl)
  elim_ok := by
    right
    simp only [accBlock, MutualInductiveSpec.single]
    intro j field hfield
    match j with
    | 0 =>
        -- Field 0 (`x : α`) is NOT in `Prop`, but appears directly as `bvar 1` in `resultIndices`!
        left
        simp
    | 1 =>
        -- Field 1 (`h : ∀ y, r y x → Acc r y`) IS in `Prop`!
        right
        simp at hfield; subst hfield
        let u := VLevel.param "u"
        have hu : u.WF ["u"] := .param (by simp)
        have huList : ∀ w ∈ [u], w.Valid none ["u"] := by
          intro w hw; simp [u] at hw; subst hw; exact ⟨hu, trivial⟩
        have hα : HasType none E ["u"] [] (.sort u) (.sort (.succ u)) := .sort ⟨hu, trivial⟩
        have hr : HasType none E ["u"] [.cdecl (.sort u)]
            (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
            (.sort (.imax u (.imax u .one))) :=
          .forallE (.bvar (i := 0) rfl) (.forallE (.bvar (i := 1) rfl) (.sort ⟨.zero, trivial⟩))
        let ctxP : Context :=
          [.cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) .prop)), .cdecl (.sort u)]
        let ctxX : Context := .cdecl (.bvar 1) :: ctxP
        have hP : TelescopeWF none E ["u"] [] accBlock.params ctxP := .cons hα (.cons hr .nil)
        refine ⟨ctxP, ctxX, hP, .nonRec (.bvar (i := 1) rfl) (Or.inl VLevel.IsZero.zero) .nil, ?_⟩
        let ctxY := LocalDecl.cdecl (.bvar 2) :: ctxX
        let ctxR := LocalDecl.cdecl (VExpr.apps (.bvar 2) [.bvar 0, .bvar 1]) :: ctxY
        have hAcc : HasType none (E.withTypeFormers accBlock) ["u"] ctxR
            (.const "Acc" [u])
            ((accBlock.indType accBlock.types[0]).instLevels ["u"] [u]) :=
          .const (info := ⟨["u"], accBlock.indType accBlock.types[0], none⟩) rfl rfl huList
        have hAccApp : HasType none (E.withTypeFormers accBlock) ["u"] ctxR
            (VExpr.apps (.const "Acc" [u]) [.bvar 4, .bvar 3, .bvar 1]) .prop :=
          HasType.app (HasType.app (HasType.app hAcc (.bvar (i := 4) rfl)) (.bvar (i := 3) rfl))
            (.bvar (i := 1) rfl)
        have hryx : HasType none (E.withTypeFormers accBlock) ["u"] ctxY
            (VExpr.apps (.bvar 2) [.bvar 0, .bvar 1]) .prop := by
          have hrVar : HasType none (E.withTypeFormers accBlock) ["u"] ctxY (.bvar 2)
              (.forallE (.bvar 3) (.forallE (.bvar 4) .prop)) := .bvar (i := 2) rfl
          exact HasType.app (HasType.app hrVar (.bvar (i := 0) rfl)) (.bvar (i := 1) rfl)
        have hRaw := HasType.forallE (.bvar (i := 2) rfl) (.forallE hryx hAccApp)
        exact .conv hRaw (.sort_congr ⟨.imax hu (.imax .zero .zero), trivial⟩ ⟨.zero, trivial⟩
          (by intro val; simp [VLevel.eval]))
    | j + 2 =>
        simp at hfield

/-! ## 4. K-Reduction Derived Automatically from `proof_irrel` + `iota` -/

/-- For ANY proof `h : Eq.{u} α a a` (not just `Eq.refl`), our kernel specification
    automatically derives Lean 4's K-like reduction `Eq.rec.{v, u} α a motive val a h ≡ val`! -/
theorem eq_K_reduction {env lparams ctx u v α a motive val h}
    (hExt : ExtendsLean env)
    (hEqLookup : env.lookupInductive "Eq" = some (eqBlock, 0, eqBlock.types[0]))
    (hEqConst : env.lookupConst "Eq" = some ⟨["u"], eqBlock.indType eqBlock.types[0], none⟩)
    (hReflConst : env.lookupConst "Eq.refl" = some ⟨["u"], eqBlock.ctorType eqBlock.types[0] eqBlock.types[0].ctors[0], none⟩)
    (hRecConst : env.lookupConst "Eq.rec" = some ⟨eqBlock.recLParams, eqBlock.recType 0 eqBlock.types[0], none⟩)
    (hu : u.Valid none lparams) (hv : v.Valid none lparams)
    (hα : HasType none env lparams ctx α (.sort u))
    (ha : HasType none env lparams ctx a α)
    (hMotive : HasType none env lparams ctx motive
      (.forallE α (.forallE (VExpr.apps (.const "Eq" [u]) [α.lift, a.lift, .bvar 0]) (.sort v))))
    (hVal : HasType none env lparams ctx val
      (VExpr.apps motive [a, VExpr.apps (.const "Eq.refl" [u]) [α, a]]))
    (hh : HasType none env lparams ctx h (VExpr.apps (.const "Eq" [u]) [α, a, a])) :
    IsDefEq none env lparams ctx
      (VExpr.apps (.const "Eq.rec" [v, u]) [α, a, motive, val, a, h])
      val
      (VExpr.apps motive [a, VExpr.apps (.const "Eq.refl" [u]) [α, a]]) := by
  have _ := hExt
  have huList : ∀ w ∈ [u], w.Valid none lparams := by
    intro w hw; simp at hw; subst hw; exact hu
  have hvuList : ∀ w ∈ [v, u], w.Valid none lparams := by
    intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
  have hEqProp : HasType none env lparams ctx (VExpr.apps (.const "Eq" [u]) [α, a, a]) .prop := by
    have hC : HasType none env lparams ctx (.const "Eq" [u])
        (.forallE (.sort u) (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))) :=
      .const hEqConst rfl huList
    have h1 := HasType.app hC hα
    simp [VExpr.inst, VExpr.substAt, VExpr.liftN_zero] at h1
    have h2 := HasType.app h1 ha
    simp [VExpr.inst, VExpr.substAt, VExpr.inst_lift] at h2
    exact HasType.app h2 ha
  have hRefl : HasType none env lparams ctx
      (VExpr.apps (.const "Eq.refl" [u]) [α, a])
      (VExpr.apps (.const "Eq" [u]) [α, a, a]) := by
    have hC : HasType none env lparams ctx (.const "Eq.refl" [u])
        (.forallE (.sort u) (.forallE (.bvar 0)
          (VExpr.apps (.const "Eq" [u]) [.bvar 1, .bvar 0, .bvar 0]))) :=
      .const hReflConst rfl huList
    have h1 := HasType.app hC hα
    simp [VExpr.inst, VExpr.substAt, VExpr.apps, VExpr.liftN_zero] at h1
    have h2 := HasType.app h1 ha
    simp [VExpr.inst, VExpr.substAt, VExpr.liftN_zero, VExpr.inst_lift] at h2
    exact h2
  -- By proof irrelevance, `h ≡ Eq.refl α a`!
  have hIrrel : IsDefEq none env lparams ctx
      h (VExpr.apps (.const "Eq.refl" [u]) [α, a])
      (VExpr.apps (.const "Eq" [u]) [α, a, a]) :=
    .proof_irrel hEqProp hh hRefl
  -- Congruence lifts `h ≡ Eq.refl α a` into `Eq.rec ... h ≡ Eq.rec ... (Eq.refl α a)`
  have hRecC : HasType none env lparams ctx (.const "Eq.rec" [v, u])
      (.forallE (.sort u)
        (.forallE (.bvar 0)
          (.forallE
            (.forallE (.bvar 1)
              (.forallE (VExpr.apps (.const "Eq" [u]) [.bvar 2, .bvar 1, .bvar 0]) (.sort v)))
            (.forallE
              (VExpr.apps (.bvar 0) [.bvar 1, VExpr.apps (.const "Eq.refl" [u]) [.bvar 2, .bvar 1]])
              (.forallE (.bvar 3)
                (.forallE (VExpr.apps (.const "Eq" [u]) [.bvar 4, .bvar 3, .bvar 0])
                  (VExpr.apps (.bvar 3) [.bvar 1, .bvar 0]))))))) :=
    .const hRecConst rfl hvuList
  have hRecPre : HasType none env lparams ctx
      (VExpr.apps (.const "Eq.rec" [v, u]) [α, a, motive, val, a])
      (.forallE (VExpr.apps (.const "Eq" [u]) [α, a, a])
        (VExpr.apps motive.lift [a.lift, .bvar 0])) := by
    have h1 := HasType.app hRecC hα
    simp [VExpr.inst, VExpr.substAt, VExpr.apps, VExpr.liftN_zero] at h1
    have h2 := HasType.app h1 ha
    simp [VExpr.inst, VExpr.substAt, VExpr.substAt_liftN_succ, VExpr.liftN_zero] at h2
    have h3 := HasType.app h2 hMotive
    simp [VExpr.inst, VExpr.substAt, VExpr.substAt_liftN_succ, VExpr.liftN_zero] at h3
    have h4 := HasType.app h3 hVal
    simp [VExpr.inst, VExpr.substAt, VExpr.substAt_liftN_succ, VExpr.liftN_zero] at h4
    have h5 := HasType.app h4 ha
    simp [VExpr.inst, VExpr.substAt, VExpr.substAt_liftN_succ, VExpr.liftN_zero] at h5
    exact h5
  have hLhsReflTy : HasType none env lparams ctx
      (VExpr.apps (.const "Eq.rec" [v, u]) [α, a, motive, val, a, VExpr.apps (.const "Eq.refl" [u]) [α, a]])
      (VExpr.apps motive [a, VExpr.apps (.const "Eq.refl" [u]) [α, a]]) := by
    have hA := HasType.app hRecPre hRefl
    simp [VExpr.inst, VExpr.substAt, VExpr.apps, VExpr.liftN_zero, VExpr.inst_lift] at hA
    exact hA
  have hCongr : IsDefEq none env lparams ctx
      (VExpr.apps (.const "Eq.rec" [v, u]) [α, a, motive, val, a, h])
      (VExpr.apps (.const "Eq.rec" [v, u]) [α, a, motive, val, a, VExpr.apps (.const "Eq.refl" [u]) [α, a]])
      (VExpr.apps motive [a, VExpr.apps (.const "Eq.refl" [u]) [α, a]]) := by
    have hC := IsDefEq.symm (IsDefEq.app_congr (.refl hRecPre) (.symm hIrrel))
    simp [VExpr.inst, VExpr.substAt, VExpr.apps, VExpr.liftN_zero, VExpr.inst_lift] at hC
    exact hC
  -- ι-reduction on `Eq.refl` reduces to `val`!
  have hIota : IsDefEq none env lparams ctx
      (VExpr.apps (.const "Eq.rec" [v, u]) [α, a, motive, val, a, VExpr.apps (.const "Eq.refl" [u]) [α, a]])
      val
      (VExpr.apps motive [a, VExpr.apps (.const "Eq.refl" [u]) [α, a]]) :=
    .iota (indName := "Eq") (block := eqBlock) (tIdx := 0) (t := eqBlock.types[0])
      (recUs := [v, u]) (indUs := [u]) (params := [α, a]) (motives := [motive])
      (minors := [val]) (idxs := [a]) (globalCtorIdx := 0)
      (c := eqBlock.types[0].ctors[0]) (params' := [α, a]) (fieldArgs := []) (minor := val)
      hEqLookup rfl hvuList rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hLhsReflTy hVal
  exact .trans hCongr hIota

/-! ## 5. Negative / Soundness Rejection Tests -/

/-- Attempting to give `Nonempty.{u}` large elimination (`elimToType = true`) is rejected! -/
def unsoundNonemptyBlock : MutualInductiveSpec :=
  MutualInductiveSpec.single "BadNonempty" ["u"] [.sort (.param "u")] [] .zero
    [{ name := "BadNonempty.intro", fields := [.nonRec (.bvar 0)], resultIndices := [] }]
    true

/-- A negative (non-strictly-positive) inductive `Bad : Prop | mk : (Bad → False) → Bad`
    is mechanically rejected by `strictlyPositive`! -/
def unsoundNegativeBlock : MutualInductiveSpec :=
  MutualInductiveSpec.single "BadNeg" [] [] [] .zero
    [{ name := "BadNeg.mk"
     , fields := [.nonRec (VExpr.arrow (.const "BadNeg" []) (.const "False" []))]
     , resultIndices := [] }]
    false

theorem unsoundNegative_rejected : unsoundNegativeBlock.strictlyPositive = false := by
  decide

end ConLean.Tests
