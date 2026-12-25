import Lean
import ConLean.Checker

namespace ConLean.Bridge

open Lean

/-! # Real Lean 4 → `ConLean` Translator & End-to-End Checker

Translates REAL declarations straight out of Lean 4's elaborated `Lean.Environment`
into `ConLean`'s `VLevel` / `VExpr` / `Decl`, and verifies them with `ConLean.Checker`
(without invoking Lean's C++ kernel!).

This empirically tests whether `ConLean`'s specification truly matches real Lean 4 code
(including `String` literals, nested inductives compiled to mutual inductives, opaque
theorems, structure-η recursor reduction, and kernel `Nat` literal arithmetic).
-/

def trLevel : Lean.Level → Except String VLevel
  | .zero => return .zero
  | .succ l => return .succ (← trLevel l)
  | .max l₁ l₂ => return .max (← trLevel l₁) (← trLevel l₂)
  | .imax l₁ l₂ => return .imax (← trLevel l₁) (← trLevel l₂)
  | .param n => return .param n.toString
  | .mvar _ => throw "unexpected level metavariable"

def trExpr : Lean.Expr → Except String VExpr
  | .bvar i => return .bvar i
  | .sort u => return .sort (← trLevel u)
  | .const n us => return .const n.toString (← us.mapM trLevel)
  | .app f a => return .app (← trExpr f) (← trExpr a)
  | .lam _ ty body _ => return .lam (← trExpr ty) (← trExpr body)
  | .forallE _ ty body _ => return .forallE (← trExpr ty) (← trExpr body)
  | .letE _ ty val body _ => return .letE (← trExpr ty) (← trExpr val) (← trExpr body)
  | .proj s idx e => return .proj s.toString idx (← trExpr e)
  | .lit (.natVal n) => return .lit (.natVal n)
  | .lit (.strVal s) => return .lit (.strVal s)
  | .mdata _ e => trExpr e
  | .fvar _ => throw "unexpected free variable in closed declaration"
  | .mvar _ => throw "unexpected metavariable in closed declaration"

/-- Peel `n` leading `forallE` binders from a `VExpr`. -/
def peelForalls (n : Nat) (e : VExpr) : Except String (List VExpr × VExpr) := do
  let rec go : Nat → VExpr → List VExpr → Except String (List VExpr × VExpr)
    | 0, body, acc => return (acc.reverse, body)
    | k + 1, .forallE dom body, acc => go k body (dom :: acc)
    | k + 1, other, _ => throw s!"expected {k + 1} more forallE binders, got {repr other}"
  go n e []

/-- Peel ALL leading `forallE` binders from a `VExpr`. -/
def peelAllForalls (e : VExpr) : List VExpr × VExpr :=
  let rec go : VExpr → List VExpr → List VExpr × VExpr
    | .forallE dom body, acc => go body (dom :: acc)
    | other, acc => (acc.reverse, other)
  go e []

/-- Metadata for a nested container inductive compiled into a mutual copy. -/
structure NestedEntry where
  typeIdx : Nat
  auxName : String
  toName : String
  containerName : Lean.Name
  containerUs : List VLevel
  containerArgs : List VExpr -- in `params` context (using original `I` names)
  auxLevel : VLevel
  auxSpec : InductiveTypeSpec
  /-- Per-constructor list of field actions: `none` = pass as-is, `some toFn` = wrap with `toFn`,
      with `isRec = true` meaning use the recursor's `ih` variable instead of the field itself. -/
  ctorWraps : List (String × List (Bool × Option String))

/-- State used while compiling a nested inductive block into a pure mutual inductive + wrappers. -/
structure NestedCompileState where
  nextIdx : Nat
  entries : List NestedEntry := []

/-- Compile a nested inductive (e.g. `Lean.Syntax` or `RoseTree`) into a pure strictly-positive
    `MutualInductiveSpec` plus transparent `defnDecl` aliases/wrappers, mirroring Lean 4's
    `elim_nested_inductive` kernel pass. Every emitted declaration is checked from scratch by
    `ConLean.Checker` (nothing is axiomatized!). -/
partial def compileNestedInductive (env : Lean.Environment) (ival : Lean.InductiveVal) :
    Except String (List Decl) := do
  let lparams := ival.levelParams.map Name.toString
  let lparamExprs := lparams.map VLevel.param
  let blockNames := ival.all.map Name.toString
  let firstTy ← trExpr ival.type
  let (params, _) ← peelForalls ival.numParams firstTy
  let numParams := ival.numParams
  let recName := ival.name ++ `rec
  let elimToType ←
    match env.find? recName with
    | some (.recInfo rval) => pure (decide (rval.levelParams.length > ival.levelParams.length))
    | _ => throw s!"missing recursor '{recName}' in Lean environment"
  -- Helper: register a nested container application `C cUs cArgs` (in `params` context)
  let rec registerNested (cName : Lean.Name) (cUs : List VLevel) (cArgs : List VExpr)
      (st : NestedCompileState) : Except String (NestedEntry × NestedCompileState) := do
    -- Reuse existing entry if identical `(cName, cUs, cArgs)`
    if let some existing := st.entries.find? (fun e =>
        e.containerName == cName && e.containerUs == cUs && e.containerArgs == cArgs) then
      return (existing, st)
    let some (.inductInfo cVal) := env.find? cName
      | throw s!"nested container '{cName}' is not an inductive type"
    if cVal.all.length != 1 || cVal.numIndices != 0 || cVal.isNested then
      throw s!"unsupported nested container '{cName}' (mutual/indexed/nested)"
    if cArgs.length != cVal.numParams then
      throw s!"nested container '{cName}' arity mismatch"
    let cLParams := cVal.levelParams.map Name.toString
    let cTy ← trExpr cVal.type
    let (_, cAfterParams) ← peelForalls cVal.numParams cTy
    let .sort cRawLvl := cAfterParams
      | throw s!"nested container '{cName}' does not end in a Sort"
    let auxLevel := cRawLvl.inst cLParams cUs
    let myIdx := st.nextIdx
    let auxName := s!"{ival.name}._nested_{myIdx}"
    let toName := s!"{ival.name}._toNested_{myIdx}"
    let cSelfExpr := VExpr.apps (.const cName.toString cUs) cArgs
    -- Reserve slot before recursing on constructors (handles recursive containers like `List`)
    let placeholder : NestedEntry :=
      { typeIdx := myIdx, auxName, toName, containerName := cName, containerUs := cUs
        containerArgs := cArgs, auxLevel
        auxSpec := { name := auxName, indices := [], level := auxLevel, ctors := [] }
        ctorWraps := [] }
    let mut curSt : NestedCompileState :=
      { nextIdx := myIdx + 1, entries := st.entries ++ [placeholder] }
    let mut auxCtors : List CtorSpec := []
    let mut ctorWraps : List (String × List (Bool × Option String)) := []
    for ctorName in cVal.ctors do
      let some (.ctorInfo ccVal) := env.find? ctorName
        | throw s!"missing container constructor '{ctorName}'"
      let ccTy ← trExpr ccVal.type
      let (_, ccAfterParams) ← peelForalls ccVal.numParams ccTy
      let (rawCCFields, _) ← peelForalls ccVal.numFields ccAfterParams
      let mut auxFields : List CtorField := []
      let mut wraps : List (Bool × Option String) := []
      let mut fieldPos : Nat := 0
      for rawF in rawCCFields do
        -- Instantiate container level params & substitute container args at depth `fieldPos`
        -- (note: `VExpr.substOuter` already lifts substituted values by `fieldPos`!)
        let fInst := VExpr.substOuter fieldPos cArgs (rawF.instLevels cLParams cUs)
        if fInst == VExpr.liftN fieldPos 0 cSelfExpr then
          -- Recursive field of container `C` itself (e.g. `List.cons`'s tail)
          auxFields := auxFields ++ [CtorField.recArg myIdx [] []]
          wraps := wraps ++ [(true, none)]
        else if !fInst.containsAnyConst blockNames then
          auxFields := auxFields ++ [CtorField.nonRec fInst]
          wraps := wraps ++ [(false, none)]
        else
          -- Either a direct occurrence of `I ∈ blockNames` or another nested container `C₂`
          let (fHead, fArgs) := Checker.getAppFnArgs fInst
          match fHead with
          | .const headName headUs =>
              match blockNames.idxOf? headName with
              | some targetIdx =>
                  auxFields := auxFields ++ [CtorField.recArg targetIdx [] []]
                  wraps := wraps ++ [(false, none)]
              | none =>
                  -- Unshift `fArgs` by `fieldPos` (containers like `Array`/`List` have non-dependent params)
                  let unshiftedArgs := fArgs.map fun a => VExpr.substOuter 0 (List.replicate fieldPos (.sort .zero)) a
                  let (subEntry, nextSt) ← registerNested headName.toName headUs unshiftedArgs curSt
                  curSt := nextSt
                  auxFields := auxFields ++ [CtorField.recArg subEntry.typeIdx [] []]
                  wraps := wraps ++ [(false, some subEntry.toName)]
          | _ =>
              throw s!"unsupported nested field in container '{cName}': {repr fInst}"
        fieldPos := fieldPos + 1
      let shortCtor := match ctorName with | .str _ s => s | _ => ctorName.toString
      let auxCtorName := s!"{auxName}.{shortCtor}"
      auxCtors := auxCtors ++ [{ name := auxCtorName, fields := auxFields, resultIndices := [] }]
      ctorWraps := ctorWraps ++ [(auxCtorName, wraps)]
    let finalEntry : NestedEntry :=
      { placeholder with
        auxSpec := { name := auxName, indices := [], level := auxLevel, ctors := auxCtors }
        ctorWraps }
    -- Update our entry in `curSt.entries`
    let updatedEntries := curSt.entries.map fun e => if e.typeIdx == myIdx then finalEntry else e
    return (finalEntry, { curSt with entries := updatedEntries })

  -- Translate the main inductive types in `ival.all`
  let mut st : NestedCompileState := { nextIdx := ival.all.length }
  let mut rawTypes : List InductiveTypeSpec := []
  let mut typeDefs : List Decl := []
  let mut ctorDefs : List Decl := []
  for indName in ival.all do
    let some (.inductInfo tVal) := env.find? indName
      | throw s!"missing mutual inductive '{indName}'"
    if tVal.numIndices != 0 then
      throw s!"indexed nested inductive '{indName}' is not supported"
    let tTy ← trExpr tVal.type
    let (_, afterParams) ← peelForalls numParams tTy
    let .sort level := afterParams
      | throw s!"inductive '{indName}' does not end in a Sort"
    let rawIndName := indName.toString ++ "._raw"
    typeDefs := typeDefs ++
      [.defnDecl indName.toString lparams tTy (.const rawIndName lparamExprs)]
    let mut rawCtors : List CtorSpec := []
    for ctorName in tVal.ctors do
      let some (.ctorInfo cVal) := env.find? ctorName
        | throw s!"missing constructor '{ctorName}'"
      let cTy ← trExpr cVal.type
      let (_, afterCtorParams) ← peelForalls cVal.numParams cTy
      let (rawFieldTys, _) ← peelForalls cVal.numFields afterCtorParams
      let mut fields : List CtorField := []
      let mut fieldWrappers : List (Option String) := []
      let mut fieldPos : Nat := 0
      for fTy in rawFieldTys do
        if !fTy.containsAnyConst blockNames then
          fields := fields ++ [.nonRec fTy]
          fieldWrappers := fieldWrappers ++ [none]
        else
          let (argTys, fRet) := peelAllForalls fTy
          let (fHead, fArgs) := Checker.getAppFnArgs fRet
          match fHead with
          | .const headName headUs =>
              match blockNames.idxOf? headName with
              | some targetIdx =>
                  if argTys.any (·.containsAnyConst blockNames) then
                    throw s!"non-positive nested occurrence in '{ctorName}'"
                  fields := fields ++ [.recArg targetIdx argTys []]
                  fieldWrappers := fieldWrappers ++ [none]
              | none =>
                  if !argTys.isEmpty then
                    throw s!"higher-order nested container in '{ctorName}' is not supported"
                  let unshiftedArgs := fArgs.map fun a => VExpr.substOuter 0 (List.replicate fieldPos (.sort .zero)) a
                  let (entry, st') ← registerNested headName.toName headUs unshiftedArgs st
                  st := st'
                  fields := fields ++ [.recArg entry.typeIdx [] []]
                  fieldWrappers := fieldWrappers ++ [some entry.toName]
          | _ => throw s!"unsupported nested field in '{ctorName}': {repr fTy}"
        fieldPos := fieldPos + 1
      let rawCtorName := ctorName.toString ++ "._raw"
      rawCtors := rawCtors ++ [{ name := rawCtorName, fields, resultIndices := [] }]
      -- Wrapper `def ctorName := fun params fields => rawCtorName lparams params (wrap fields...)`
      let totalBinders := numParams + rawFieldTys.length
      let paramVars := (List.range numParams).map fun i => VExpr.bvar (totalBinders - 1 - i)
      let fieldVars := ((List.range rawFieldTys.length).zip fieldWrappers).map fun (j, w?) =>
        let fv := VExpr.bvar (rawFieldTys.length - 1 - j)
        match w? with
        | none => fv
        | some toName => VExpr.apps (.const toName lparamExprs) (paramVars ++ [fv])
      let body := VExpr.apps (.const rawCtorName lparamExprs) (paramVars ++ fieldVars)
      let val := VExpr.lams (params ++ rawFieldTys) body
      ctorDefs := ctorDefs ++ [.defnDecl ctorName.toString lparams cTy val]
    rawTypes := rawTypes ++ [{ name := rawIndName, indices := [], level, ctors := rawCtors }]

  -- Build the pure mutual inductive block: `rawTypes ++ auxTypes`
  let auxTypes := st.entries.map (·.auxSpec)
  let rawBlock : MutualInductiveSpec :=
    { lparams, params, types := rawTypes ++ auxTypes, elimToType }

  -- Emit `toNested_k` conversion functions in REVERSE entry order (innermost containers first,
  -- e.g. `List` before `Array`!)
  let mut toDefs : List Decl := []
  for entry in st.entries.reverse do
    let some (.inductInfo cVal) := env.find? entry.containerName
      | throw s!"missing container '{entry.containerName}'"
    let cLParams := cVal.levelParams.map Name.toString
    let paramVars := (List.range numParams).map fun i => VExpr.bvar (numParams - 1 - i)
    let srcTy := VExpr.apps (.const entry.containerName.toString entry.containerUs) entry.containerArgs
    let dstTy := VExpr.apps (.const entry.auxName lparamExprs) paramVars
    let toTy := VExpr.foralls params (.forallE srcTy dstTy.lift)
    -- Recursor application: `C.rec (auxLevel :: cUs) cArgs (fun _ => dstTy) minor₀ ... minorₘ`
    let recNameC := entry.containerName.toString ++ ".rec"
    let recUs := entry.auxLevel :: entry.containerUs
    let motive := VExpr.lam srcTy dstTy.lift
    let mut minors : List VExpr := []
    for (ctorName, (auxCtorName, wraps)) in cVal.ctors.zip entry.ctorWraps do
      let some (.ctorInfo ccVal) := env.find? ctorName
        | throw s!"missing container ctor '{ctorName}'"
      let ccTy ← trExpr ccVal.type
      let (_, ccAfterParams) ← peelForalls ccVal.numParams ccTy
      let (rawCCFields, _) ← peelForalls ccVal.numFields ccAfterParams
      -- Instantiate container level params & args in each constructor field
      let instFields := ((List.range rawCCFields.length).zip rawCCFields).map fun (j, f) =>
        VExpr.substOuter j entry.containerArgs (f.instLevels cLParams entry.containerUs)
      -- Count recursive fields (each adds an `ih : dstTy` binder after the field binders)
      let recIndices := ((List.range wraps.length).zip wraps).filterMap fun (j, (isRec, _)) =>
        if isRec then some j else none
      let numFields := instFields.length
      let numRecs := recIndices.length
      let ihTys := (List.range numRecs).map fun k => VExpr.liftN (numFields + k) 0 dstTy
      let totalMinor := numFields + numRecs
      let paramVarsM := paramVars.map (VExpr.liftN totalMinor 0)
      -- Build arguments to `auxCtorName`: params + each field (using `ih` if `isRec`, or `toSub` if `some toSub`)
      let mut auxArgs : List VExpr := paramVarsM
      let mut recCursor := 0
      for (j, (isRec, wrap?)) in (List.range wraps.length).zip wraps do
        if isRec then
          let ihVar := VExpr.bvar (numRecs - 1 - recCursor)
          auxArgs := auxArgs ++ [ihVar]
          recCursor := recCursor + 1
        else
          let fVar := VExpr.bvar (totalMinor - 1 - j)
          match wrap? with
          | none => auxArgs := auxArgs ++ [fVar]
          | some subTo =>
              auxArgs := auxArgs ++ [VExpr.apps (.const subTo lparamExprs) (paramVarsM ++ [fVar])]
      let minorBody := VExpr.apps (.const auxCtorName lparamExprs) auxArgs
      minors := minors ++ [VExpr.lams (instFields ++ ihTys) minorBody]
    let toBody := VExpr.apps (.const recNameC recUs) (entry.containerArgs ++ [motive] ++ minors)
    let toVal := VExpr.lams params toBody
    toDefs := toDefs ++ [.defnDecl entry.toName lparams toTy toVal]

  return [.inductDecl rawBlock] ++ typeDefs ++ toDefs ++ ctorDefs

/-- Translate a real `Lean.InductiveVal` (and its entire mutual block `ival.all`) into a
    `ConLean.MutualInductiveSpec`. -/
def trMutualInductive (env : Lean.Environment) (ival : Lean.InductiveVal) :
    Except String MutualInductiveSpec := do
  if ival.isNested then
    throw s!"nested inductive '{ival.name}' requires compileNestedInductive"
  let lparams := ival.levelParams.map Name.toString
  let blockNames := ival.all.map Name.toString
  let firstTy ← trExpr ival.type
  let (params, _) ← peelForalls ival.numParams firstTy
  -- Determine `elimToType` from the first recursor's level parameter count
  let recName := ival.name ++ `rec
  let elimToType ←
    match env.find? recName with
    | some (.recInfo rval) => pure (decide (rval.levelParams.length > ival.levelParams.length))
    | _ => throw s!"missing recursor '{recName}' in Lean environment"
  let mut types : List InductiveTypeSpec := []
  for indName in ival.all do
    let some (.inductInfo tVal) := env.find? indName
      | throw s!"missing mutual inductive '{indName}'"
    let tTy ← trExpr tVal.type
    let (_, afterParams) ← peelForalls ival.numParams tTy
    let (indices, sortExpr) ← peelForalls tVal.numIndices afterParams
    let .sort level := sortExpr
      | throw s!"inductive '{indName}' does not end in a Sort: {repr sortExpr}"
    let mut ctors : List CtorSpec := []
    for ctorName in tVal.ctors do
      let some (.ctorInfo cVal) := env.find? ctorName
        | throw s!"missing constructor '{ctorName}'"
      let cTy ← trExpr cVal.type
      let (_, afterCtorParams) ← peelForalls cVal.numParams cTy
      let (rawFieldTys, retExpr) ← peelForalls cVal.numFields afterCtorParams
      let mut fields : List CtorField := []
      for fTy in rawFieldTys do
        let (argTys, fRet) := peelAllForalls fTy
        let (fHead, fArgs) := Checker.getAppFnArgs fRet
        match fHead with
        | .const headName _ =>
            match blockNames.idxOf? headName with
            | some targetIdx =>
                if fArgs.length < ival.numParams then
                  throw s!"recArg in '{ctorName}' has fewer args than numParams"
                let idxArgs := fArgs.drop ival.numParams
                fields := fields ++ [.recArg targetIdx argTys idxArgs]
            | none =>
                fields := fields ++ [.nonRec fTy]
        | _ =>
            fields := fields ++ [.nonRec fTy]
      let (retHead, retArgs) := Checker.getAppFnArgs retExpr
      match retHead with
      | .const headName _ =>
          if headName != indName.toString then
            throw s!"constructor '{ctorName}' returns '{headName}', expected '{indName}'"
          if retArgs.length != ival.numParams + tVal.numIndices then
            throw s!"constructor '{ctorName}' return arg count mismatch"
          let resultIndices := retArgs.drop ival.numParams
          ctors := ctors ++ [{ name := ctorName.toString, fields, resultIndices }]
      | _ => throw s!"constructor '{ctorName}' return type is not a constant application"
    types := types ++ [{ name := indName.toString, indices, level, ctors }]
  return { lparams, params, types, elimToType }

/-- Collect all constant names referenced in a `Lean.Expr`. -/
def collectConsts (e : Lean.Expr) (acc : NameSet := {}) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f a => collectConsts a (collectConsts f acc)
  | .lam _ ty b _ => collectConsts b (collectConsts ty acc)
  | .forallE _ ty b _ => collectConsts b (collectConsts ty acc)
  | .letE _ ty v b _ => collectConsts b (collectConsts v (collectConsts ty acc))
  | .proj s _ x => collectConsts x (acc.insert s)
  | .lit (.strVal _) =>
      acc.insert `String
        |>.insert `String.ofList
        |>.insert `Char
        |>.insert `Char.ofNat
        |>.insert `List
        |>.insert `List.nil
        |>.insert `List.cons
  | .mdata _ x => collectConsts x acc
  | _ => acc

/-- Map a constructor or recursor name to its canonical inductive block head name,
    so dependencies flow through the `inductDecl` that declares them. -/
def canonicalDeclName (env : Lean.Environment) (n : Name) : Name :=
  match env.find? n with
  | some (.inductInfo iv) => iv.all.headD n
  | some (.ctorInfo cv) =>
      match env.find? cv.induct with
      | some (.inductInfo iv) => iv.all.headD cv.induct
      | _ => cv.induct
  | some (.recInfo rv) =>
      match rv.all.head? with
      | some h => h
      | none => n
  | _ => n

/-- Check whether `n` is already provided by `ConLean.Prelude.leanPreludeEnv`. -/
def isInPrelude (env : Lean.Environment) (n : Name) : Bool :=
  let s := n.toString
  if Checker.initLeanEnv.consts.contains s then true
  else
    let canon := canonicalDeclName env n
    Checker.initLeanEnv.consts.contains canon.toString

/-- Collect all transitive dependencies of `roots` in topological order (excluding prelude). -/
partial def collectDepsTopo (env : Lean.Environment) (roots : List Name) : List Name :=
  let rec visit (n : Name) (visited : NameSet) (order : List Name) : NameSet × List Name :=
    let canon := canonicalDeclName env n
    if visited.contains canon || isInPrelude env canon then
      (visited, order)
    else
      let visited := visited.insert canon
      let deps : NameSet :=
        match env.find? canon with
        | some (.defnInfo dv) => collectConsts dv.value (collectConsts dv.type {})
        | some (.thmInfo tv) => collectConsts tv.value (collectConsts tv.type {})
        | some (.opaqueInfo ov) => collectConsts ov.value (collectConsts ov.type {})
        | some (.axiomInfo av) => collectConsts av.type {}
        | some (.inductInfo iv) =>
            iv.all.foldl (fun acc indN =>
              match env.find? indN with
              | some (.inductInfo tVal) =>
                  let acc := collectConsts tVal.type acc
                  tVal.ctors.foldl (fun a cN =>
                    match env.find? cN with
                    | some (.ctorInfo cVal) => collectConsts cVal.type a
                    | _ => a) acc
              | _ => acc) {}
        | _ => {}
      let (visited, order) :=
        deps.foldl (fun (v, o) dep => visit dep v o) (visited, order)
      (visited, canon :: order)
  let (_, revOrder) := roots.foldl (fun (v, o) r => visit r v o) ({}, [])
  revOrder.reverse

/-- Translate a single canonical declaration from `Lean.Environment` into one or more `ConLean.Decl`s
    (nested inductives compile into a pure mutual inductive plus transparent wrapper definitions). -/
def trCanonicalDecls (env : Lean.Environment) (n : Name) : Except String (List Decl) := do
  match env.find? n with
  | none => throw s!"declaration '{n}' not found in Lean environment"
  | some (.defnInfo dv) =>
      return [.defnDecl dv.name.toString (dv.levelParams.map Name.toString)
        (← trExpr dv.type) (← trExpr dv.value)]
  | some (.thmInfo tv) =>
      return [.opaqueDecl tv.name.toString (tv.levelParams.map Name.toString)
        (← trExpr tv.type) (← trExpr tv.value)]
  | some (.opaqueInfo ov) =>
      return [.opaqueDecl ov.name.toString (ov.levelParams.map Name.toString)
        (← trExpr ov.type) (← trExpr ov.value)]
  | some (.inductInfo iv) =>
      if iv.isNested then
        compileNestedInductive env iv
      else
        return [.inductDecl (← trMutualInductive env iv)]
  | some (.axiomInfo av) =>
      throw s!"unsupported external axiom '{av.name}'"
  | some (.quotInfo _) =>
      return [.quotDecl]
  | some (.ctorInfo _) | some (.recInfo _) =>
      throw s!"unexpected non-canonical ctor/rec '{n}'"

/-- Translate a single canonical non-nested declaration from `Lean.Environment` into `ConLean.Decl`. -/
def trCanonicalDecl (env : Lean.Environment) (n : Name) : Except String Decl := do
  match ← trCanonicalDecls env n with
  | [d] => return d
  | _ => throw s!"declaration '{n}' expanded to multiple ConLean declarations; use trCanonicalDecls"

structure CheckReport where
  checkedCount : Nat := 0
  checkedNames : List String := []
  failures : List (String × String) := []

/-- Translate and type-check `roots` (plus all their transitive non-prelude dependencies!)
    from a real `Lean.Environment` using `ConLean.Checker`. -/
def checkRealLeanDecls (leanEnv : Lean.Environment) (roots : List Name) : CheckReport :=
  let topo := collectDepsTopo leanEnv roots
  let rec goDecls (cenv : Checker.CheckerEnv) (nStr : String) :
      List Decl → Except String Checker.CheckerEnv
    | [] => .ok cenv
    | d :: ds =>
        match Checker.checkAndAddDecl cenv d with
        | .error err => .error err
        | .ok cenv' => goDecls cenv' nStr ds
  let rec go (cenv : Checker.CheckerEnv) (rep : CheckReport) : List Name → CheckReport
    | [] => rep
    | n :: rest =>
        match trCanonicalDecls leanEnv n with
        | .error err =>
            go cenv { rep with failures := rep.failures ++ [(n.toString, s!"[translate] {err}")] } rest
        | .ok decls =>
            match goDecls cenv n.toString decls with
            | .error err =>
                go cenv { rep with failures := rep.failures ++ [(n.toString, s!"[check] {err}")] } rest
            | .ok cenv' =>
                go cenv' { rep with
                  checkedCount := rep.checkedCount + 1
                  checkedNames := rep.checkedNames ++ [n.toString] } rest
  go Checker.initLeanEnv {} topo

end ConLean.Bridge
