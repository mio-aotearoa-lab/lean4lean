import ConLean.Kernel
import Std.Data.HashMap

namespace ConLean.Checker

/-! # Executable Type Checker Matching `ConLean`'s Kernel Specification

This module implements an executable kernel checker directly over `ConLean.VLevel`,
`ConLean.VExpr`, and `ConLean.Decl` (without calling Lean's C++ kernel), so we can test
real, large elaborated Lean 4 developments directly against our `ConLean` specification.
-/

/-! ## 1. Exact Universe Level Decision Procedure -/

def levelParamsOf (l : VLevel) : List String :=
  let rec go : VLevel → List String → List String
    | .zero, acc => acc
    | .succ l, acc => go l acc
    | .max l₁ l₂, acc => go l₂ (go l₁ acc)
    | .imax l₁ l₂, acc => go l₂ (go l₁ acc)
    | .param x, acc => if acc.contains x then acc else x :: acc
  go l []

/-- Combine two already-simplified levels with `max`. -/
def mkMax : VLevel → VLevel → VLevel
  | .zero, r => r
  | l, .zero => l
  | l, r => if l == r then l else .max l r

/-- Normalize `VLevel` given a partial assignment where each param in `zeros` is 0
    and every other param is ≥ 1 (so `imax a b` reduces cleanly!). -/
def simplifyLevel (zeros : List String) : VLevel → VLevel
  | .zero => .zero
  | .succ l => .succ (simplifyLevel zeros l)
  | .max l₁ l₂ => mkMax (simplifyLevel zeros l₁) (simplifyLevel zeros l₂)
  | .imax l₁ l₂ =>
      let r := simplifyLevel zeros l₂
      match r with
      | .zero => .zero
      | _ => mkMax (simplifyLevel zeros l₁) r
  | .param x => if zeros.contains x then .zero else .param x

/-- Decompose an `imax`-free level into a list of `(Option param, offset)` summands
    whose maximum equals the level. -/
def flattenMax : VLevel → List (Option String × Nat)
  | .zero => [(none, 0)]
  | .succ l => (flattenMax l).map fun (p, k) => (p, k + 1)
  | .max l₁ l₂ => flattenMax l₁ ++ flattenMax l₂
  | .imax l₁ l₂ => flattenMax l₁ ++ flattenMax l₂
  | .param x => [(some x, 0)]

/-- Check `l₁ ≤ l₂` assuming params in `zeros` are `0`, params in `pos` are `≥ 1`,
    and all other params are unconstrained (`≥ 0`). -/
def levelLeNoImax (zeros pos : List String) (l₁ l₂ : VLevel) : Bool :=
  let s₁ := flattenMax (simplifyLevel zeros l₁)
  let s₂ := flattenMax (simplifyLevel zeros l₂)
  s₁.all fun (p₁, k₁) =>
    s₂.any fun (p₂, k₂) =>
      match p₁, p₂ with
      | none, none => k₁ ≤ k₂
      | none, some y => if pos.contains y then k₁ ≤ k₂ + 1 else k₁ ≤ k₂
      | some x, some y => x == y && k₁ ≤ k₂
      | some _, none => false

/-- Collect parameters that appear on the right-hand side of any `imax`. -/
def imaxRightParams (l : VLevel) : List String :=
  let rec go : VLevel → List String → List String
    | .zero, acc => acc
    | .succ l, acc => go l acc
    | .max l₁ l₂, acc => go l₂ (go l₁ acc)
    | .imax l₁ l₂, acc =>
        let ps := levelParamsOf l₂
        let acc' := ps.foldl (fun a x => if a.contains x then a else x :: a) acc
        go l₂ (go l₁ acc')
    | .param _, acc => acc
  go l []

/-- Exact semantic check `VLevel.Le l₁ l₂`: splits on `x = 0` vs `x ≥ 1` for every
    parameter appearing in the right-hand side of an `imax`. -/
def checkLevelLe (l₁ l₂ : VLevel) : Bool :=
  let splitParams := (imaxRightParams l₁ ++ imaxRightParams l₂).eraseDups
  let rec go (zeros pos : List String) : List String → Bool
    | [] => levelLeNoImax zeros pos l₁ l₂
    | p :: ps => go (p :: zeros) pos ps && go zeros (p :: pos) ps
  go [] [] splitParams

def checkLevelEq (l₁ l₂ : VLevel) : Bool :=
  l₁ == l₂ || (checkLevelLe l₁ l₂ && checkLevelLe l₂ l₁)

def checkLevelListEq (ls₁ ls₂ : List VLevel) : Bool :=
  ls₁.length == ls₂.length && (ls₁.zip ls₂).all fun (a, b) => checkLevelEq a b

def checkLevelZero (l : VLevel) : Bool :=
  checkLevelEq l .zero

def checkLevelPos (l : VLevel) : Bool :=
  checkLevelLe .one l

def checkLevelWF (lparams : List String) : VLevel → Bool
  | .zero => true
  | .succ l => checkLevelWF lparams l
  | .max l₁ l₂ => checkLevelWF lparams l₁ && checkLevelWF lparams l₂
  | .imax l₁ l₂ => checkLevelWF lparams l₁ && checkLevelWF lparams l₂
  | .param x => lparams.contains x

/-! ## 2. Fast Indexed Environment State -/

structure RecInfo where
  block : MutualInductiveSpec
  typeIdx : Nat
  typeSpec : InductiveTypeSpec

structure CtorInfo where
  block : MutualInductiveSpec
  typeIdx : Nat
  globalCtorIdx : Nat
  ctorSpec : CtorSpec

structure CheckerEnv where
  consts : Std.HashMap String ConstInfo := {}
  inductives : Std.HashMap String (MutualInductiveSpec × Nat × InductiveTypeSpec) := {}
  structures : Std.HashMap String (MutualInductiveSpec × InductiveTypeSpec × CtorSpec) := {}
  recursors : Std.HashMap String RecInfo := {}
  ctors : Std.HashMap String CtorInfo := {}
  hasQuot : Bool := false
  hasNat : Bool := false

namespace CheckerEnv

def addDecl (env : CheckerEnv) (d : Decl) : CheckerEnv :=
  match d with
  | .axiomDecl n lps ty =>
      { env with consts := env.consts.insert n ⟨lps, ty, none⟩ }
  | .defnDecl n lps ty val =>
      { env with consts := env.consts.insert n ⟨lps, ty, some val⟩ }
  | .opaqueDecl n lps ty _ =>
      { env with consts := env.consts.insert n ⟨lps, ty, none⟩ }
  | .quotDecl =>
      let cs := QuotSpec.names.foldl (fun m n =>
        match QuotSpec.lookup n with
        | some info => m.insert n info
        | none => m) env.consts
      { env with consts := cs, hasQuot := true }
  | .inductDecl block =>
      let env1 :=
        ((List.range block.types.length).zip block.types).foldl (fun acc (tIdx, t) =>
          let cs := acc.consts
            |>.insert t.name ⟨block.lparams, block.indType t, none⟩
            |>.insert t.recName ⟨block.recLParams, block.recType tIdx t, none⟩
          let inds := acc.inductives.insert t.name (block, tIdx, t)
          let recs := acc.recursors.insert t.recName ⟨block, tIdx, t⟩
          { acc with consts := cs, inductives := inds, recursors := recs }) env
      let env2 :=
        ((List.range block.allCtors.length).zip block.allCtors).foldl (fun acc (gIdx, (tIdx, c)) =>
          match block.types[tIdx]? with
          | some t =>
              { acc with
                consts := acc.consts.insert c.name ⟨block.lparams, block.ctorType t c, none⟩
                ctors := acc.ctors.insert c.name ⟨block, tIdx, gIdx, c⟩ }
          | none => acc) env1
      let env3 :=
        match block.asStructure? with
        | some (t, c) => { env2 with structures := env2.structures.insert t.name (block, t, c) }
        | none => env2
      let hasNat' :=
        env3.hasNat ||
          (env3.consts.contains "Nat" && env3.consts.contains "Nat.zero" && env3.consts.contains "Nat.succ")
      { env3 with hasNat := hasNat' }

def withTypeFormers (env : CheckerEnv) (block : MutualInductiveSpec) : CheckerEnv :=
  block.types.foldl (fun acc t =>
    { acc with consts := acc.consts.insert t.name ⟨block.lparams, block.indType t, none⟩ }) env

def fromEnv (decls : Env) : CheckerEnv :=
  decls.reverse.foldl addDecl {}

def containsName (env : CheckerEnv) (name : String) : Bool :=
  env.consts.contains name

end CheckerEnv

/-! ## 3. Decomposing Applications & Mutual Checker (`whnf`, `inferType`, `isDefEq`) -/

def getAppFnArgs (e : VExpr) : VExpr × List VExpr :=
  let rec go : VExpr → List VExpr → VExpr × List VExpr
    | .app f a, acc => go f (a :: acc)
    | fn, acc => (fn, acc)
  go e []

local instance : Inhabited VExpr := ⟨.sort .zero⟩

abbrev CheckM := Except String

/-- Default fuel for `whnf` / `isDefEq` / `inferType`. -/
def defaultFuel : Nat := 20000

/-- Expand a `Nat` literal one step when needed for recursor / `isDefEq`. -/
def expandNatLit : Nat → VExpr
  | 0 => .const "Nat.zero" []
  | n + 1 => .app (.const "Nat.succ" []) (.lit (.natVal n))

mutual

/-- Weak head normal form reduction implementing `ConLean`'s reduction rules:
    β, ζ, local δ, global δ, Quotient lift, mutual ι (and K-like `Eq.rec`),
    structure projection reduction, and `Nat` literal unfolding. -/
partial def whnfCore (env : CheckerEnv) (lparams : List String) (ctx : Context)
    (fuel : Nat) (e : VExpr) : CheckM VExpr := do
  if fuel == 0 then throw "whnf fuel exhausted"
  let fuel' := fuel - 1
  match e with
  | .bvar i =>
      match ctx.lookupVal i with
      | some val => whnfCore env lparams ctx fuel' val
      | none => return e
  | .letE _ val body =>
      whnfCore env lparams ctx fuel' (body.inst val)
  | .const name us =>
      match env.consts.get? name with
      | some info =>
          match info.value? with
          | some val => whnfCore env lparams ctx fuel' (val.instLevels info.lparams us)
          | none => return e
      | none => return e
  | .proj structName idx s =>
      let s' ← whnfCore env lparams ctx fuel' s
      let (fn, args) := getAppFnArgs s'
      match fn, env.structures.get? structName with
      | .const cName _, some (block, _, c) =>
          if cName == c.name && args.length == block.params.length + c.fields.length then
            match args[block.params.length + idx]? with
            | some fi => whnfCore env lparams ctx fuel' fi
            | none => return .proj structName idx s'
          else
            return .proj structName idx s'
      | _, _ => return .proj structName idx s'
  | .app _ _ =>
      let (fn, args) := getAppFnArgs e
      let fn' ← whnfCore env lparams ctx fuel' fn
      let (fnHead, fnArgs) := getAppFnArgs fn'
      let args := fnArgs ++ args
      match fnHead with
      | .lam _ body =>
          match args with
          | a :: rest =>
              whnfCore env lparams ctx fuel' (VExpr.apps (body.inst a) rest)
          | [] => return fnHead
      | .const name us =>
          -- 1. Quotient computation: `Quot.lift α r β f h (Quot.mk α r a)`
          if name == "Quot.lift" && env.hasQuot && args.length >= 6 then
            let f := args[3]!
            let q := args[5]!
            let rest := args.drop 6
            let q' ← whnfCore env lparams ctx fuel' q
            let (qFn, qArgs) := getAppFnArgs q'
            match qFn with
            | .const "Quot.mk" _ =>
                if qArgs.length == 3 then
                  let a := qArgs[2]!
                  whnfCore env lparams ctx fuel' (VExpr.apps (.app f a) rest)
                else
                  return VExpr.apps fnHead args
            | _ => return VExpr.apps fnHead args
          -- 2. Mutual inductive ι-reduction (and K-like reduction for `Eq.rec`)
          else match env.recursors.get? name with
          | some rInfo =>
              let block := rInfo.block
              let t := rInfo.typeSpec
              let p := block.params.length
              let numMotives := block.types.length
              let numMinors := block.allCtors.length
              let numIdxs := t.indices.length
              let majorPos := p + numMotives + numMinors + numIdxs
              if args.length > majorPos then
                let params := args.take p
                let motives := (args.drop p).take numMotives
                let minors := (args.drop (p + numMotives)).take numMinors
                let major := args[majorPos]!
                let extraArgs := args.drop (majorPos + 1)
                let major' ← whnfCore env lparams ctx fuel' major
                -- Expand `Nat` literals when eliminating `Nat`
                let major'' :=
                  match major' with
                  | .lit (.natVal n) => if t.name == "Nat" then expandNatLit n else major'
                  | _ => major'
                let (mFn, mArgs) := getAppFnArgs major''
                match mFn with
                | .const cName _ =>
                    match env.ctors.get? cName with
                    | some cInfo =>
                        if cInfo.block.types == block.types && cInfo.typeIdx == rInfo.typeIdx &&
                           mArgs.length == p + cInfo.ctorSpec.fields.length then
                          let fieldArgs := mArgs.drop p
                          let minor := minors[cInfo.globalCtorIdx]!
                          let recCalls :=
                            buildRecCalls block us params motives minors cInfo.ctorSpec fieldArgs
                          let reduced := VExpr.apps minor (fieldArgs ++ recCalls)
                          whnfCore env lparams ctx fuel' (VExpr.apps reduced extraArgs)
                        else
                          return VExpr.apps fnHead args
                    | none =>
                        -- K-like reduction for 0-field single-ctor `Prop` inductives (e.g. `Eq.rec`)
                        tryKReduce env lparams ctx fuel' block t us params minors args majorPos extraArgs fnHead
                | _ =>
                    tryKReduce env lparams ctx fuel' block t us params minors args majorPos extraArgs fnHead
              else
                return VExpr.apps fnHead args
          | none =>
              return VExpr.apps fnHead args
      | _ => return VExpr.apps fnHead args
  | _ => return e

/-- K-like reduction (derivable in our spec from `proof_irrel` + `iota`):
    for a single-type, single-constructor, 0-field `Prop` inductive like `Eq`,
    if the major premise's type matches the constructor's result indices, reduce to the minor! -/
partial def tryKReduce (env : CheckerEnv) (lparams : List String) (ctx : Context)
    (fuel : Nat) (block : MutualInductiveSpec) (t : InductiveTypeSpec)
    (recUs : List VLevel) (params minors args : List VExpr)
    (_majorPos : Nat) (extraArgs : List VExpr) (fn' : VExpr) : CheckM VExpr := do
  match block.types, t.ctors with
  | [t0], [c] =>
      if checkLevelZero t0.level && c.fields.isEmpty && minors.length == 1 then
        let indUs := if block.elimToType then recUs.tail else recUs
        let idxs := (args.drop (block.params.length + 1 + 1)).take t0.indices.length
        let expectedIdxs := c.resultIndices.map fun idxE =>
          VExpr.substOuter 0 params (idxE.instLevels block.lparams indUs)
        let mut allEq := idxs.length == expectedIdxs.length
        for (a, b) in idxs.zip expectedIdxs do
          if allEq then
            allEq ← isDefEqCore env lparams ctx fuel a b
        if allEq then
          whnfCore env lparams ctx fuel (VExpr.apps minors[0]! extraArgs)
        else
          return VExpr.apps fn' args
      else
        return VExpr.apps fn' args
  | _, _ => return VExpr.apps fn' args

/-- Infer the type of `e` under `env; lparams; ctx` (implements `HasType`). -/
partial def inferTypeCore (env : CheckerEnv) (lparams : List String) (ctx : Context)
    (fuel : Nat) (e : VExpr) : CheckM VExpr := do
  if fuel == 0 then throw "inferType fuel exhausted"
  let fuel' := fuel - 1
  match e with
  | .bvar i =>
      match ctx.lookupType i with
      | some ty => return ty
      | none => throw s!"unbound bvar #{i} (ctx depth {ctx.length})"
  | .sort u =>
      if !checkLevelWF lparams u then
        throw s!"ill-formed universe level {repr u}"
      return .sort (.succ u)
  | .const name us =>
      match env.consts.get? name with
      | none => throw s!"unknown constant '{name}'"
      | some info =>
          if us.length != info.lparams.length then
            throw s!"constant '{name}' expects {info.lparams.length} levels, got {us.length}"
          for u in us do
            if !checkLevelWF lparams u then
              throw s!"ill-formed level {repr u} in constant '{name}'"
          return info.type.instLevels info.lparams us
  | .app f a =>
      let fTy ← inferTypeCore env lparams ctx fuel' f
      let fTyW ← whnfCore env lparams ctx fuel' fTy
      match fTyW with
      | .forallE dom body =>
          let aTy ← inferTypeCore env lparams ctx fuel' a
          if !(← isDefEqCore env lparams ctx fuel' aTy dom) then
            throw s!"application type mismatch:\n  fn: {repr f}\n  expected arg ty: {repr dom}\n  actual arg ty:   {repr aTy}"
          return body.inst a
      | _ => throw s!"expected function type for {repr f}, got {repr fTyW}"
  | .lam dom body =>
      let _ ← ensureSort env lparams ctx fuel' dom
      let bodyTy ← inferTypeCore env lparams (.cdecl dom :: ctx) fuel' body
      return .forallE dom bodyTy
  | .forallE dom body =>
      let u ← ensureSort env lparams ctx fuel' dom
      let v ← ensureSort env lparams (.cdecl dom :: ctx) fuel' body
      return .sort (.imax u v)
  | .letE dom val body =>
      let _ ← ensureSort env lparams ctx fuel' dom
      let valTy ← inferTypeCore env lparams ctx fuel' val
      if !(← isDefEqCore env lparams ctx fuel' valTy dom) then
        throw s!"let value type mismatch"
      let bodyTy ← inferTypeCore env lparams (.ldef dom val :: ctx) fuel' body
      return bodyTy.inst val
  | .proj structName idx s =>
      match env.structures.get? structName with
      | none => throw s!"'{structName}' is not a structure-like inductive"
      | some (block, t, c) =>
          let sTy ← inferTypeCore env lparams ctx fuel' s
          let sTyW ← whnfCore env lparams ctx fuel' sTy
          let (sFn, sArgs) := getAppFnArgs sTyW
          match sFn with
          | .const fnName us =>
              if fnName != structName then
                throw s!"projection '{structName}.{idx}' applied to '{fnName}'"
              if us.length != block.lparams.length || sArgs.length != block.params.length then
                throw s!"projection '{structName}.{idx}' arity mismatch"
              match c.fields[idx]? with
              | some (.nonRec fieldTy) =>
                  let projTy := computeProjType block structName us sArgs s idx fieldTy
                  -- Lean 4 Prop projection soundness check!
                  let instLvl := t.level.inst block.lparams us
                  if !checkLevelPos instLvl && !block.elimToType then
                    let projSort ← ensureSort env lparams ctx fuel' projTy
                    if !checkLevelZero projSort then
                      throw s!"invalid projection '{structName}.{idx}': cannot project non-Prop from non-subsingleton Prop"
                  return projTy
              | _ => throw s!"projection index {idx} out of bounds for '{structName}'"
          | _ => throw s!"projection '{structName}.{idx}' applied to non-structure type {repr sTyW}"
  | .lit (.natVal _) =>
      if !env.hasNat then
        throw "Nat literal used before Nat is declared"
      return .const "Nat" []

/-- Verify `ty` is a type (`Sort u`) and return `u`. -/
partial def ensureSort (env : CheckerEnv) (lparams : List String) (ctx : Context)
    (fuel : Nat) (ty : VExpr) : CheckM VLevel := do
  let s ← inferTypeCore env lparams ctx fuel ty
  let sW ← whnfCore env lparams ctx fuel s
  match sW with
  | .sort u => return u
  | _ => throw s!"expected a Sort for type {repr ty}, got {repr sW}"

/-- Check whether `e` is a proof (its type has sort `Prop`). -/
partial def isProof (env : CheckerEnv) (lparams : List String) (ctx : Context)
    (fuel : Nat) (e : VExpr) : CheckM (Option VExpr) := do
  let ty ← inferTypeCore env lparams ctx fuel e
  let sort ← whnfCore env lparams ctx fuel (← inferTypeCore env lparams ctx fuel ty)
  match sort with
  | .sort u => if checkLevelZero u then return some ty else return none
  | _ => return none

/-- Definitional equality checker implementing typed `IsDefEq`:
    syntactic equality, proof irrelevance, `whnf`, structural congruence,
    function η, structure η, and `Nat` literal equality. -/
partial def isDefEqCore (env : CheckerEnv) (lparams : List String) (ctx : Context)
    (fuel : Nat) (e₁ e₂ : VExpr) : CheckM Bool := do
  if e₁ == e₂ then return true
  if fuel == 0 then throw "isDefEq fuel exhausted"
  let fuel' := fuel - 1
  -- 1. Quick structural check before proof-irrelevance / WHNF (avoids O(2^n) inferType calls!)
  match e₁, e₂ with
  | .sort u₁, .sort u₂ => return checkLevelEq u₁ u₂
  | .const n₁ ls₁, .const n₂ ls₂ =>
      if n₁ == n₂ && checkLevelListEq ls₁ ls₂ then return true
  | .app f₁ a₁, .app f₂ a₂ =>
      if ← isDefEqCore env lparams ctx fuel' f₁ f₂ then
        if ← isDefEqCore env lparams ctx fuel' a₁ a₂ then
          return true
  | .lam d₁ b₁, .lam d₂ b₂ =>
      if ← isDefEqCore env lparams ctx fuel' d₁ d₂ then
        if ← isDefEqCore env lparams (.cdecl d₁ :: ctx) fuel' b₁ b₂ then
          return true
  | .forallE d₁ b₁, .forallE d₂ b₂ =>
      if ← isDefEqCore env lparams ctx fuel' d₁ d₂ then
        if ← isDefEqCore env lparams (.cdecl d₁ :: ctx) fuel' b₁ b₂ then
          return true
  | .proj s₁ i₁ x₁, .proj s₂ i₂ x₂ =>
      if s₁ == s₂ && i₁ == i₂ then
        if ← isDefEqCore env lparams ctx fuel' x₁ x₂ then
          return true
  | _, _ => pure ()
  -- 2. Proof irrelevance check (only when terms aren't structurally equal!)
  match (← isProof env lparams ctx fuel' e₁), (← isProof env lparams ctx fuel' e₂) with
  | some p₁, some p₂ =>
      if ← isDefEqCore env lparams ctx fuel' p₁ p₂ then
        return true
  | _, _ => pure ()
  -- Reduce both sides to WHNF
  let w₁ ← whnfCore env lparams ctx fuel' e₁
  let w₂ ← whnfCore env lparams ctx fuel' e₂
  if w₁ == w₂ then return true
  -- Expand Nat literals if comparing literal against Nat.zero / Nat.succ
  let (w₁, w₂) :=
    match w₁, w₂ with
    | .lit (.natVal n), .const "Nat.zero" _ => (expandNatLit n, w₂)
    | .lit (.natVal n), .app (.const "Nat.succ" _) _ => (expandNatLit n, w₂)
    | .const "Nat.zero" _, .lit (.natVal n) => (w₁, expandNatLit n)
    | .app (.const "Nat.succ" _) _, .lit (.natVal n) => (w₁, expandNatLit n)
    | _, _ => (w₁, w₂)
  if w₁ == w₂ then return true
  match w₁, w₂ with
  | .sort u₁, .sort u₂ => return checkLevelEq u₁ u₂
  | .const n₁ ls₁, .const n₂ ls₂ =>
      return n₁ == n₂ && checkLevelListEq ls₁ ls₂
  | .bvar i₁, .bvar i₂ => return i₁ == i₂
  | .lit l₁, .lit l₂ => return l₁ == l₂
  | .app _ _, .app _ _ =>
      let (f₁, args₁) := getAppFnArgs w₁
      let (f₂, args₂) := getAppFnArgs w₂
      if args₁.length == args₂.length then
        if ← isDefEqCore env lparams ctx fuel' f₁ f₂ then
          let mut ok := true
          for (a₁, a₂) in args₁.zip args₂ do
            if ok then
              ok ← isDefEqCore env lparams ctx fuel' a₁ a₂
          if ok then return true
      -- Try structure η if one side is a structure constructor!
      tryStructEta env lparams ctx fuel' w₁ w₂
  | .lam d₁ b₁, .lam d₂ b₂ =>
      if ← isDefEqCore env lparams ctx fuel' d₁ d₂ then
        isDefEqCore env lparams (.cdecl d₁ :: ctx) fuel' b₁ b₂
      else return false
  | .forallE d₁ b₁, .forallE d₂ b₂ =>
      if ← isDefEqCore env lparams ctx fuel' d₁ d₂ then
        isDefEqCore env lparams (.cdecl d₁ :: ctx) fuel' b₁ b₂
      else return false
  | .proj s₁ i₁ x₁, .proj s₂ i₂ x₂ =>
      if s₁ == s₂ && i₁ == i₂ then
        isDefEqCore env lparams ctx fuel' x₁ x₂
      else
        tryStructEta env lparams ctx fuel' w₁ w₂
  -- Function η: `fun x => b` vs non-lambda `f`
  | .lam d b, f =>
      let fTy ← whnfCore env lparams ctx fuel' (← inferTypeCore env lparams ctx fuel' f)
      match fTy with
      | .forallE d' _ =>
          if ← isDefEqCore env lparams ctx fuel' d d' then
            isDefEqCore env lparams (.cdecl d :: ctx) fuel' b (.app f.lift (.bvar 0))
          else return false
      | _ => return false
  | f, .lam d b =>
      let fTy ← whnfCore env lparams ctx fuel' (← inferTypeCore env lparams ctx fuel' f)
      match fTy with
      | .forallE d' _ =>
          if ← isDefEqCore env lparams ctx fuel' d d' then
            isDefEqCore env lparams (.cdecl d :: ctx) fuel' (.app f.lift (.bvar 0)) b
          else return false
      | _ => return false
  | _, _ =>
      tryStructEta env lparams ctx fuel' w₁ w₂

/-- Structure η check: if one side is `c params f₀ ... fₙ` (for a non-`Prop` structure)
    and the other is `s`, check `fᵢ ≡ s.i` for all fields `i`. -/
partial def tryStructEta (env : CheckerEnv) (lparams : List String) (ctx : Context)
    (fuel : Nat) (w₁ w₂ : VExpr) : CheckM Bool := do
  let checkOne (ctorTerm other : VExpr) : CheckM Bool := do
    let (fn, args) := getAppFnArgs ctorTerm
    match fn with
    | .const cName us =>
        match env.ctors.get? cName with
        | some cInfo =>
            match cInfo.block.asStructure? with
            | some (t, c) =>
                if checkLevelPos (t.level.inst cInfo.block.lparams us) &&
                   args.length == cInfo.block.params.length + c.fields.length then
                  let oTy ← whnfCore env lparams ctx fuel (← inferTypeCore env lparams ctx fuel other)
                  let (oFn, oArgs) := getAppFnArgs oTy
                  match oFn with
                  | .const tName _ =>
                      if tName == t.name && oArgs.length == cInfo.block.params.length then
                        let fieldArgs := args.drop cInfo.block.params.length
                        let mut ok := true
                        for (i, fi) in (List.range fieldArgs.length).zip fieldArgs do
                          if ok then
                            ok ← isDefEqCore env lparams ctx fuel fi (.proj t.name i other)
                        return ok
                      else return false
                  | _ => return false
                else return false
            | none => return false
        | none => return false
    | _ => return false
  if ← checkOne w₁ w₂ then return true
  checkOne w₂ w₁

end

/-! ## 4. Checking Global Declarations (`ValidExtStep`) -/

def checkTelescope (env : CheckerEnv) (lparams : List String) (ctx : Context)
    (tys : List VExpr) : CheckM Context := do
  let mut c := ctx
  for ty in tys do
    let _ ← ensureSort env lparams c defaultFuel ty
    c := .cdecl ty :: c
  return c

/-- Validate a single `Decl` against `env` (mirroring `ValidExtStep` + `InductiveBlockWF`)
    and return the extended `CheckerEnv`. -/
def checkAndAddDecl (env : CheckerEnv) (d : Decl) : CheckM CheckerEnv := do
  match d with
  | .axiomDecl name _ _ =>
      throw s!"user axiom '{name}' is not allowed in ExtendsLean"
  | .quotDecl =>
      if env.hasQuot then throw "quotDecl already added"
      return env.addDecl d
  | .defnDecl name lparams ty val | .opaqueDecl name lparams ty val =>
      if env.containsName name then
        throw s!"duplicate declaration '{name}'"
      if !lparams.eraseDups.length == lparams.length then
        throw s!"duplicate level params in '{name}'"
      let _ ← ensureSort env lparams [] defaultFuel ty
      let valTy ← inferTypeCore env lparams [] defaultFuel val
      if !(← isDefEqCore env lparams [] defaultFuel valTy ty) then
        throw s!"definition '{name}' body type mismatch:\n  expected: {repr ty}\n  inferred: {repr valTy}"
      return env.addDecl d
  | .inductDecl block =>
      if block.types.isEmpty then throw "empty mutual inductive block"
      if block.lparams.eraseDups.length != block.lparams.length then
        throw "duplicate level params in inductive block"
      if block.declaredNames.eraseDups.length != block.declaredNames.length then
        throw "duplicate declared names in inductive block"
      for n in block.declaredNames do
        if env.containsName n then throw s!"duplicate name '{n}' in inductive block"
      if !block.strictlyPositive then
        throw s!"inductive block {block.types.map (·.name)} failed strict positivity check"
      let ctxP ← checkTelescope env block.lparams [] block.params
      let envTF := env.withTypeFormers block
      for t in block.types do
        if !checkLevelWF block.lparams t.level then
          throw s!"ill-formed level in inductive '{t.name}'"
        let _ ← checkTelescope env block.lparams ctxP t.indices
        for c in t.ctors do
          if c.resultIndices.length != t.indices.length then
            throw s!"constructor '{c.name}' has {c.resultIndices.length} result indices, expected {t.indices.length}"
          let mut ctxF := ctxP
          let mut j := 0
          for field in c.fields do
            match field with
            | .nonRec fty =>
                let u ← ensureSort env block.lparams ctxF defaultFuel fty
                if !checkLevelZero t.level && !checkLevelLe u t.level then
                  throw s!"constructor '{c.name}' field {j} universe {repr u} > {repr t.level}"
                ctxF := .cdecl fty :: ctxF
            | .recArg targetIdx argTys idxArgs =>
                if targetIdx >= block.types.length then
                  throw s!"constructor '{c.name}' field {j} invalid targetIdx {targetIdx}"
                let _ ← checkTelescope env block.lparams ctxF argTys
                let fty := block.fieldType 0 j (.recArg targetIdx argTys idxArgs)
                let u ← ensureSort envTF block.lparams ctxF defaultFuel fty
                if !checkLevelZero t.level && !checkLevelLe u t.level then
                  throw s!"constructor '{c.name}' rec field {j} universe {repr u} > {repr t.level}"
                ctxF := .cdecl fty :: ctxF
            j := j + 1
          let retExpr :=
            VExpr.apps (t.constExpr block.lparams)
              (VExpr.bvarRangeShift block.params.length c.fields.length ++ c.resultIndices)
          let retTy ← inferTypeCore envTF block.lparams ctxF defaultFuel retExpr
          if !(← isDefEqCore envTF block.lparams ctxF defaultFuel retTy (.sort t.level)) then
            throw s!"constructor '{c.name}' return type mismatch: got {repr retTy}, expected Sort {repr t.level}"
      -- Subsingleton elimination check
      if block.elimToType then
        let allPos := block.types.all (fun t => checkLevelPos t.level)
        if !allPos then
          match block.types with
          | [t] =>
              match t.ctors with
              | [] => pure ()
              | [c] =>
                  let f := c.fields.length
                  let mut ctxF := ctxP
                  for (j, field) in (List.range f).zip c.fields do
                    let fty := block.fieldType 0 j field
                    let isIndex := c.resultIndices.contains (.bvar (f - 1 - j))
                    if !isIndex then
                      let u ← ensureSort envTF block.lparams ctxF defaultFuel fty
                      if !checkLevelZero u then
                        throw s!"inductive '{t.name}' cannot large-eliminate: field {j} is neither Prop nor an index"
                    ctxF := .cdecl fty :: ctxF
              | _ => throw s!"Prop inductive '{t.name}' with ≥2 constructors cannot large-eliminate"
          | _ => throw s!"mutual Prop inductive block cannot large-eliminate"
      return env.addDecl d

/-- Start from Lean 4's verified `Prelude.leanPreludeEnv`. -/
def initLeanEnv : CheckerEnv :=
  CheckerEnv.fromEnv Prelude.leanPreludeEnv

end ConLean.Checker
