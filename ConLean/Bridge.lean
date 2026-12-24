import Lean
import ConLean.Checker

namespace ConLean.Bridge

open Lean

/-! # Real Lean 4 → `ConLean` Translator & End-to-End Checker

Translates REAL declarations straight out of Lean 4's elaborated `Lean.Environment`
into `ConLean`'s `VLevel` / `VExpr` / `Decl`, and verifies them with `ConLean.Checker`
(without invoking Lean's C++ kernel!).

This empirically tests whether `ConLean`'s specification truly matches real Lean 4 code,
and immediately surfaces any feature gap (e.g., `String` literals, nested inductives,
kernel `Nat` arithmetic shortcuts, etc.).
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
  | .lit (.strVal s) => throw s!"unsupported String literal: {repr s}"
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

/-- Translate a real `Lean.InductiveVal` (and its entire mutual block `ival.all`) into a
    `ConLean.MutualInductiveSpec`. -/
def trMutualInductive (env : Lean.Environment) (ival : Lean.InductiveVal) :
    Except String MutualInductiveSpec := do
  if ival.isNested then
    throw s!"nested inductive '{ival.name}' is not directly supported (compiles to mutual inductive)"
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

/-- Translate a single canonical declaration from `Lean.Environment` into `ConLean.Decl`. -/
def trCanonicalDecl (env : Lean.Environment) (n : Name) : Except String Decl := do
  match env.find? n with
  | none => throw s!"declaration '{n}' not found in Lean environment"
  | some (.defnInfo dv) =>
      return .defnDecl dv.name.toString (dv.levelParams.map Name.toString)
        (← trExpr dv.type) (← trExpr dv.value)
  | some (.thmInfo tv) =>
      return .defnDecl tv.name.toString (tv.levelParams.map Name.toString)
        (← trExpr tv.type) (← trExpr tv.value)
  | some (.opaqueInfo ov) =>
      return .opaqueDecl ov.name.toString (ov.levelParams.map Name.toString)
        (← trExpr ov.type) (← trExpr ov.value)
  | some (.inductInfo iv) =>
      return .inductDecl (← trMutualInductive env iv)
  | some (.axiomInfo av) =>
      throw s!"unsupported external axiom '{av.name}'"
  | some (.quotInfo _) =>
      return .quotDecl
  | some (.ctorInfo _) | some (.recInfo _) =>
      throw s!"unexpected non-canonical ctor/rec '{n}'"

structure CheckReport where
  checkedCount : Nat := 0
  checkedNames : List String := []
  failures : List (String × String) := []

/-- Translate and type-check `roots` (plus all their transitive non-prelude dependencies!)
    from a real `Lean.Environment` using `ConLean.Checker`. -/
def checkRealLeanDecls (leanEnv : Lean.Environment) (roots : List Name) : CheckReport :=
  let topo := collectDepsTopo leanEnv roots
  let rec go (cenv : Checker.CheckerEnv) (rep : CheckReport) : List Name → CheckReport
    | [] => rep
    | n :: rest =>
        match trCanonicalDecl leanEnv n with
        | .error err =>
            go cenv { rep with failures := rep.failures ++ [(n.toString, s!"[translate] {err}")] } rest
        | .ok decl =>
            match Checker.checkAndAddDecl cenv decl with
            | .error err =>
                go cenv { rep with failures := rep.failures ++ [(n.toString, s!"[check] {err}")] } rest
            | .ok cenv' =>
                go cenv' { rep with
                  checkedCount := rep.checkedCount + 1
                  checkedNames := rep.checkedNames ++ [n.toString] } rest
  go Checker.initLeanEnv {} topo

end ConLean.Bridge
