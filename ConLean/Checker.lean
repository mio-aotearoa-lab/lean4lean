import ConLean.Kernel
import Std.Data.HashMap

namespace ConLean.Checker

/-! # Executable Type Checker Matching `ConLean`'s Kernel Specification

This module implements an executable kernel checker directly over `ConLean.VLevel`,
`ConLean.VExpr`, and `ConLean.Decl` (without calling Lean's C++ kernel), featuring:
- Exact universe level decision procedure (`checkLevelLe` / `checkLevelEq`)
- Lazy height-ordered δ-reduction (`whnfNoDelta` + `isDefEqDelta`)
- Per-declaration memoization (`CheckCache`) for `inferType`, `whnf`, and `isDefEq`
- Conservative Lean 4 kernel `Nat` literal arithmetic reductions (`reduceNat`)
- Full `String` literal typing and kernel expansion (`VExpr.expandStrLit`)
- Mutual ι-reduction, K-like `Prop` reduction, `Quot.lift`, projections, structure η, and proof irrelevance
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

/-! ## 2. Fast Indexed Environment State with Definition Heights -/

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
  defnHeights : Std.HashMap String Nat := {}
  inductives : Std.HashMap String (MutualInductiveSpec × Nat × InductiveTypeSpec) := {}
  structures : Std.HashMap String (MutualInductiveSpec × InductiveTypeSpec × CtorSpec) := {}
  recursors : Std.HashMap String RecInfo := {}
  ctors : Std.HashMap String CtorInfo := {}
  hasQuot : Bool := false
  hasNat : Bool := false

namespace CheckerEnv

/-- Maximum definition height of any constant occurring in `e` (for lazy delta ordering). -/
def maxDefnHeight (heights : Std.HashMap String Nat) : VExpr → Nat
  | .bvar _ | .sort _ | .lit _ => 0
  | .const name _ => heights.getD name 0
  | .app f a => Nat.max (maxDefnHeight heights f) (maxDefnHeight heights a)
  | .lam d b => Nat.max (maxDefnHeight heights d) (maxDefnHeight heights b)
  | .forallE d b => Nat.max (maxDefnHeight heights d) (maxDefnHeight heights b)
  | .letE d v b =>
      Nat.max (maxDefnHeight heights d) (Nat.max (maxDefnHeight heights v) (maxDefnHeight heights b))
  | .proj _ _ s => maxDefnHeight heights s

def addDecl (env : CheckerEnv) (d : Decl) : CheckerEnv :=
  match d with
  | .axiomDecl n lps ty =>
      { env with consts := env.consts.insert n ⟨lps, ty, none⟩ }
  | .defnDecl n lps ty val =>
      let h := maxDefnHeight env.defnHeights val + 1
      { env with
        consts := env.consts.insert n ⟨lps, ty, some val⟩
        defnHeights := env.defnHeights.insert n h }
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

def hasString (env : CheckerEnv) : Bool :=
  env.consts.contains "String" &&
  env.consts.contains "String.ofList" &&
  env.consts.contains "Char" &&
  env.consts.contains "Char.ofNat" &&
  env.consts.contains "List.nil" &&
  env.consts.contains "List.cons"

def isTransparent (env : CheckerEnv) (name : String) : Bool :=
  match env.consts.get? name with
  | some info => info.value?.isSome
  | none => false

def unfoldConst? (env : CheckerEnv) (name : String) (us : List VLevel) : Option VExpr :=
  match env.consts.get? name with
  | some info => info.value?.map fun val => val.instLevels info.lparams us
  | none => none

end CheckerEnv

/-! ## 3. Decomposing Applications, Per-Decl Cache, and Mutual Checker -/

def getAppFnArgs (e : VExpr) : VExpr × List VExpr :=
  let rec go : VExpr → List VExpr → VExpr × List VExpr
    | .app f a, acc => go f (a :: acc)
    | fn, acc => (fn, acc)
  go e []

local instance : Inhabited VExpr := ⟨.sort .zero⟩

structure CheckCtx where
  id : Nat := 0
  decls : Context := []

structure CheckCache where
  nextCtxId : Nat := 1
  inferCache : Std.HashMap (Nat × VExpr) VExpr := {}
  inferQuickCache : Std.HashMap (Nat × VExpr) VExpr := {}
  whnfCache : Std.HashMap (Nat × VExpr) VExpr := {}
  defEqCache : Std.HashMap (Nat × VExpr × VExpr) Bool := {}
  strLitWhnfCache : Std.HashMap String VExpr := {}
  strLitTypeChecked : Bool := false

abbrev CheckM := Except String
abbrev CCheckM := StateT CheckCache (Except String)

def runCCheck (m : CCheckM α) : CheckM α :=
  (m.run {}).map Prod.fst

def pushCtx (c : CheckCtx) (d : LocalDecl) : CCheckM CheckCtx := do
  let id' := (← get).nextCtxId
  modify fun st => { st with nextCtxId := id' + 1 }
  return { id := id', decls := d :: c.decls }

/-- Fast syntactic filter: terms that can never be proofs (elements of a `Prop`). -/
def cannotBeProof : VExpr → Bool
  | .sort _ | .forallE _ _ | .lit _ => true
  | _ => false

/-- Default fuel for `whnf` / `isDefEq` / `inferType`. -/
def defaultFuel : Nat := 100000

/-- Expand a `Nat` literal one step when needed for recursor / `isDefEq`. -/
def expandNatLit : Nat → VExpr
  | 0 => .const "Nat.zero" []
  | n + 1 => .app (.const "Nat.succ" []) (.lit (.natVal n))

/-- Check if a name is one of Lean 4's kernel-accelerated `Nat` arithmetic functions.
    Note: `Nat.succ` is a constructor and is intentionally NOT reduced here. -/
def isKernelNatOp (name : String) : Bool :=
  match name with
  | "Nat.add" | "Nat.sub" | "Nat.mul" | "Nat.pow" | "Nat.gcd"
  | "Nat.div" | "Nat.mod" | "Nat.beq" | "Nat.ble"
  | "Nat.land" | "Nat.lor" | "Nat.xor" | "Nat.shiftLeft" | "Nat.shiftRight" => true
  | _ => false

/-- Try to extract a concrete `Nat` literal from an expression already in WHNF. -/
def extractNatLit? : VExpr → Option Nat
  | .lit (.natVal n) => some n
  | .const "Nat.zero" [] => some 0
  | .app (.const "Nat.succ" []) e => (extractNatLit? e).map (· + 1)
  | _ => none

mutual

/-- Reduce an expression to a concrete `Nat` literal if possible (for kernel `Nat` ops). -/
partial def toNatLit? (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (e : VExpr) : CCheckM (Option Nat) := do
  match extractNatLit? e with
  | some n => return some n
  | none =>
      let w ← whnfFull env lparams ctx fuel e
      match w with
      | .lit (.natVal n) => return some n
      | .const "Nat.zero" [] => return some 0
      | .app (.const "Nat.succ" []) a =>
          match ← toNatLit? env lparams ctx fuel a with
          | some n => return some (n + 1)
          | none => return none
      | _ => return none

/-- Conservative Lean 4 kernel `Nat` literal arithmetic shortcut (exact match with
    `src/kernel/type_checker.cpp`'s `reduce_nat`). Only fires when arguments reduce
    to concrete `Nat` literals! -/
partial def tryReduceNat (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (name : String) (args : List VExpr) : CCheckM (Option VExpr) := do
  if !env.hasNat || !isKernelNatOp name || args.length != 2 then return none
  let some a ← toNatLit? env lparams ctx fuel args[0]! | return none
  let some b ← toNatLit? env lparams ctx fuel args[1]! | return none
  match name with
  | "Nat.add" => return some (.lit (.natVal (a + b)))
  | "Nat.sub" => return some (.lit (.natVal (a - b)))
  | "Nat.mul" => return some (.lit (.natVal (a * b)))
  | "Nat.pow" =>
      -- Guard against absurdly huge exponents (e.g. symbolic/unreasonable powers)
      if b <= 1024 then return some (.lit (.natVal (a ^ b)))
      else return none
  | "Nat.gcd" => return some (.lit (.natVal (Nat.gcd a b)))
  | "Nat.div" => return some (.lit (.natVal (a / b)))
  | "Nat.mod" => return some (.lit (.natVal (a % b)))
  | "Nat.beq" =>
      if env.consts.contains "Bool.true" && env.consts.contains "Bool.false" then
        return some (.const (if a == b then "Bool.true" else "Bool.false") [])
      else return none
  | "Nat.ble" =>
      if env.consts.contains "Bool.true" && env.consts.contains "Bool.false" then
        return some (.const (if a <= b then "Bool.true" else "Bool.false") [])
      else return none
  | "Nat.land" => return some (.lit (.natVal (a &&& b)))
  | "Nat.lor" => return some (.lit (.natVal (a ||| b)))
  | "Nat.xor" => return some (.lit (.natVal (a ^^^ b)))
  | "Nat.shiftLeft" =>
      if b <= 1024 then return some (.lit (.natVal (a <<< b)))
      else return none
  | "Nat.shiftRight" => return some (.lit (.natVal (a >>> b)))
  | _ => return none

/-- Expand a `String` literal to WHNF once per distinct string (closed term, context-independent). -/
partial def whnfStrLit (env : CheckerEnv) (lparams : List String) (fuel : Nat) (str : String) :
    CCheckM VExpr := do
  if let some cached := (← get).strLitWhnfCache.get? str then
    return cached
  let res ← whnfFull env lparams {} fuel (VExpr.expandStrLit str)
  modify fun st => { st with strLitWhnfCache := st.strLitWhnfCache.insert str res }
  return res

/-- Weak head normal form **without global δ-reduction** (β, ζ, local δ, `proj`, `Quot.lift`,
    mutual ι, structure-η recursor reduction, and K-like reduction). -/
partial def whnfNoDelta (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (e : VExpr) : CCheckM VExpr := do
  if fuel == 0 then throw "whnf fuel exhausted"
  let fuel' := fuel - 1
  match e with
  | .bvar i =>
      match ctx.decls.lookupVal i with
      | some val => whnfNoDelta env lparams ctx fuel' val
      | none => return e
  | .letE _ val body =>
      whnfNoDelta env lparams ctx fuel' (body.inst val)
  | .proj structName idx s =>
      let s' ← whnfFull env lparams ctx fuel' s
      let s''' ←
        match s' with
        | .lit (.strVal str) =>
            if structName == "String" then whnfStrLit env lparams fuel' str else pure s'
        | _ => pure s'
      let (fn, args) := getAppFnArgs s'''
      match fn, env.structures.get? structName with
      | .const cName _, some (block, _, c) =>
          if cName == c.name && args.length == block.params.length + c.fields.length then
            match args[block.params.length + idx]? with
            | some fi => whnfNoDelta env lparams ctx fuel' fi
            | none => return .proj structName idx s'''
          else
            return .proj structName idx s'''
      | _, _ => return .proj structName idx s'''
  | .app _ _ =>
      let (fn, args) := getAppFnArgs e
      let fn' ← whnfNoDelta env lparams ctx fuel' fn
      let (fnHead, fnArgs) := getAppFnArgs fn'
      let args := fnArgs ++ args
      match fnHead with
      | .lam _ body =>
          match args with
          | a :: rest =>
              whnfNoDelta env lparams ctx fuel' (VExpr.apps (body.inst a) rest)
          | [] => return fnHead
      | .const name us =>
          -- 1. Quotient computation: `Quot.lift α r β f h (Quot.mk α r a)`
          if name == "Quot.lift" && env.hasQuot && args.length >= 6 then
            let f := args[3]!
            let q := args[5]!
            let rest := args.drop 6
            let q' ← whnfFull env lparams ctx fuel' q
            let (qFn, qArgs) := getAppFnArgs q'
            match qFn with
            | .const "Quot.mk" _ =>
                if qArgs.length == 3 then
                  let a := qArgs[2]!
                  whnfNoDelta env lparams ctx fuel' (VExpr.apps (.app f a) rest)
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
                let major' ← whnfFull env lparams ctx fuel' major
                -- Expand `Nat` or `String` literals when eliminating `Nat` or `String`
                let major'' ←
                  match major' with
                  | .lit (.natVal n) =>
                      if t.name == "Nat" then pure (expandNatLit n) else pure major'
                  | .lit (.strVal str) =>
                      if t.name == "String" then whnfStrLit env lparams fuel' str
                      else pure major'
                  | _ => pure major'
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
                          whnfNoDelta env lparams ctx fuel' (VExpr.apps reduced extraArgs)
                        else
                          return VExpr.apps fnHead args
                    | none =>
                        tryStructOrKReduce env lparams ctx fuel' block t us params minors args majorPos major' extraArgs fnHead
                | _ =>
                    tryStructOrKReduce env lparams ctx fuel' block t us params minors args majorPos major' extraArgs fnHead
              else
                return VExpr.apps fnHead args
          | none =>
              return VExpr.apps fnHead args
      | _ => return VExpr.apps fnHead args
  | _ => return e

/-- Full weak head normal form (including global δ-reduction + memoization). -/
partial def whnfFull (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (e : VExpr) : CCheckM VExpr := do
  if fuel == 0 then throw "whnfFull fuel exhausted"
  let key := (ctx.id, e)
  if let some cached := (← get).whnfCache.get? key then
    return cached
  let res ← whnfFullUncached env lparams ctx fuel e
  modify fun st => { st with whnfCache := st.whnfCache.insert key res }
  return res

partial def whnfFullUncached (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (e : VExpr) : CCheckM VExpr := do
  if fuel == 0 then throw "whnfFull fuel exhausted"
  let fuel' := fuel - 1
  let w ← whnfNoDelta env lparams ctx fuel' e
  let (head, args) := getAppFnArgs w
  match head with
  | .const name us =>
      -- Check kernel Nat reduction on `Nat.add` etc. before unfolding its recursive body!
      if isKernelNatOp name && args.length >= 2 then
        if let some res ← tryReduceNat env lparams ctx fuel' name (args.take 2) then
          let rest := args.drop 2
          if rest.isEmpty then return res
          else return ← whnfFullUncached env lparams ctx fuel' (VExpr.apps res rest)
      match env.unfoldConst? name us with
      | some val =>
          whnfFullUncached env lparams ctx fuel' (VExpr.apps val args)
      | none => return w
  | _ => return w

/-- Structure-η recursor reduction (`to_cnstr_when_structure`, derivable from `struct_eta` +
    `iota`) and K-like reduction (derivable from `proof_irrel` + `iota`):
    1. If `block` is a non-`Prop` structure `(t, c)`, η-expand `major'` to
       `c params (major'.0) ... (major'.(k-1))` and reduce to `minor (major'.0) ... (major'.(k-1))`.
    2. Otherwise, if `block` is a 1-type, 1-ctor, 0-field `Prop` inductive like `Eq`,
       and the major premise's indices match the constructor's result indices, reduce to `minor`. -/
partial def tryStructOrKReduce (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (block : MutualInductiveSpec) (t : InductiveTypeSpec)
    (recUs : List VLevel) (params minors args : List VExpr)
    (_majorPos : Nat) (major' : VExpr) (extraArgs : List VExpr) (fn' : VExpr) : CCheckM VExpr := do
  let indUs := if block.elimToType then recUs.tail else recUs
  match block.asStructure? with
  | some (t0, c) =>
      if checkLevelPos (t0.level.inst block.lparams indUs) && minors.length == 1 then
        let fieldProjs := (List.range c.fields.length).map fun i => VExpr.proj t0.name i major'
        let reduced := VExpr.apps minors[0]! fieldProjs
        return ← whnfNoDelta env lparams ctx fuel (VExpr.apps reduced extraArgs)
  | none => pure ()
  match block.types, t.ctors with
  | [t0], [c] =>
      if checkLevelZero t0.level && c.fields.isEmpty && minors.length == 1 then
        let idxs := (args.drop (block.params.length + 1 + 1)).take t0.indices.length
        let expectedIdxs := c.resultIndices.map fun idxE =>
          VExpr.substOuter 0 params (idxE.instLevels block.lparams indUs)
        let mut allEq := idxs.length == expectedIdxs.length
        for (a, b) in idxs.zip expectedIdxs do
          if allEq then
            allEq ← isDefEqCore env lparams ctx fuel a b
        if allEq then
          whnfNoDelta env lparams ctx fuel (VExpr.apps minors[0]! extraArgs)
        else
          return VExpr.apps fn' args
      else
        return VExpr.apps fn' args
  | _, _ => return VExpr.apps fn' args

/-- Infer the type of `e` under `env; lparams; ctx` (memoized, implements `HasType`).
    When `inferOnly = true` (used only inside `isDefEq` for `isProof` / η on already-checked
    terms, mirroring Lean 4's `type_checker::infer_type_core(e, infer_only)`), skips redundant
    re-verification of application arguments and binder sorts. -/
partial def inferTypeCore (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (e : VExpr) (inferOnly : Bool := false) : CCheckM VExpr := do
  if fuel == 0 then throw "inferType fuel exhausted"
  let key := (ctx.id, e)
  if inferOnly then
    let st ← get
    if let some cached := st.inferQuickCache.get? key then
      return cached
    if let some cached := st.inferCache.get? key then
      return cached
    let res ← inferTypeUncached env lparams ctx (fuel - 1) e true
    modify fun st => { st with inferQuickCache := st.inferQuickCache.insert key res }
    return res
  else
    if let some cached := (← get).inferCache.get? key then
      return cached
    let res ← inferTypeUncached env lparams ctx (fuel - 1) e false
    modify fun st => { st with inferCache := st.inferCache.insert key res }
    return res

partial def inferTypeUncached (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel' : Nat) (e : VExpr) (inferOnly : Bool) : CCheckM VExpr := do
  match e with
  | .bvar i =>
      match ctx.decls.lookupType i with
      | some ty => return ty
      | none => throw s!"unbound bvar #{i} (ctx depth {ctx.decls.length})"
  | .sort u =>
      if !inferOnly && !checkLevelWF lparams u then
        throw s!"ill-formed universe level {repr u}"
      return .sort (.succ u)
  | .const name us =>
      match env.consts.get? name with
      | none => throw s!"unknown constant '{name}'"
      | some info =>
          if !inferOnly then
            if us.length != info.lparams.length then
              throw s!"constant '{name}' expects {info.lparams.length} levels, got {us.length}"
            for u in us do
              if !checkLevelWF lparams u then
                throw s!"ill-formed level {repr u} in constant '{name}'"
          return info.type.instLevels info.lparams us
  | .app f a =>
      let fTy ← inferTypeCore env lparams ctx fuel' f inferOnly
      let fTyW ← whnfFull env lparams ctx fuel' fTy
      match fTyW with
      | .forallE dom body =>
          if !inferOnly then
            let aTy ← inferTypeCore env lparams ctx fuel' a false
            if !(← isDefEqCore env lparams ctx fuel' aTy dom) then
              throw s!"application type mismatch:\n  fn: {repr f}\n  expected arg ty: {repr dom}\n  actual arg ty:   {repr aTy}"
          return body.inst a
      | _ => throw s!"expected function type for {repr f}, got {repr fTyW}"
  | .lam dom body =>
      if !inferOnly then
        let _ ← ensureSort env lparams ctx fuel' dom
      let ctx' ← pushCtx ctx (.cdecl dom)
      let bodyTy ← inferTypeCore env lparams ctx' fuel' body inferOnly
      return .forallE dom bodyTy
  | .forallE dom body =>
      let u ← ensureSort env lparams ctx fuel' dom inferOnly
      let ctx' ← pushCtx ctx (.cdecl dom)
      let v ← ensureSort env lparams ctx' fuel' body inferOnly
      return .sort (.imax u v)
  | .letE dom val body =>
      if !inferOnly then
        let _ ← ensureSort env lparams ctx fuel' dom
        let valTy ← inferTypeCore env lparams ctx fuel' val false
        if !(← isDefEqCore env lparams ctx fuel' valTy dom) then
          throw s!"let value type mismatch"
      let ctx' ← pushCtx ctx (.ldef dom val)
      let bodyTy ← inferTypeCore env lparams ctx' fuel' body inferOnly
      return bodyTy.inst val
  | .proj structName idx s =>
      match env.structures.get? structName with
      | none => throw s!"'{structName}' is not a structure-like inductive"
      | some (block, t, c) =>
          let sTy ← inferTypeCore env lparams ctx fuel' s inferOnly
          let sTyW ← whnfFull env lparams ctx fuel' sTy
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
                  if !inferOnly then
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
  | .lit (.strVal _) =>
      if !env.hasString then
        throw "String literal used before String/Char/List are declared"
      -- Verify `VExpr.expandStrLit` actually types to `String` (matching `HasType.strLit`),
      -- checked once per declaration on `""` and `"a"` (covers nil, cons, Char.ofNat, String.ofList).
      if !inferOnly && !(← get).strLitTypeChecked then
        for sample in ["", "a"] do
          let expTy ← inferTypeCore env lparams {} fuel' (VExpr.expandStrLit sample) false
          if !(← isDefEqCore env lparams {} fuel' expTy (.const "String" [])) then
            throw s!"String literal expansion does not have type String (got {repr expTy})"
        modify fun st => { st with strLitTypeChecked := true }
      return .const "String" []

/-- Verify `ty` is a type (`Sort u`) and return `u`. -/
partial def ensureSort (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (ty : VExpr) (inferOnly : Bool := false) : CCheckM VLevel := do
  let s ← inferTypeCore env lparams ctx fuel ty inferOnly
  let sW ← whnfFull env lparams ctx fuel s
  match sW with
  | .sort u => return u
  | _ => throw s!"expected a Sort for type {repr ty}, got {repr sW}"

/-- Check whether `e` is a proof (its type has sort `Prop`), using fast `inferOnly` inference. -/
partial def isProof (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (e : VExpr) : CCheckM (Option VExpr) := do
  if cannotBeProof e then return none
  let ty ← inferTypeCore env lparams ctx fuel e true
  let sort ← whnfFull env lparams ctx fuel (← inferTypeCore env lparams ctx fuel ty true)
  match sort with
  | .sort u => if checkLevelZero u then return some ty else return none
  | _ => return none

/-- Compare argument lists pairwise under `isDefEqCore`. -/
partial def isDefEqArgs (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (args₁ args₂ : List VExpr) : CCheckM Bool := do
  if args₁.length != args₂.length then return false
  for (a₁, a₂) in args₁.zip args₂ do
    if !(← isDefEqCore env lparams ctx fuel a₁ a₂) then
      return false
  return true

/-- Definitional equality checker with memoization, lazy height-ordered δ-reduction,
    proof irrelevance, function η, structure η, and `Nat`/`String` literal rules. -/
partial def isDefEqCore (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (e₁ e₂ : VExpr) : CCheckM Bool := do
  if e₁ == e₂ then return true
  if fuel == 0 then throw "isDefEq fuel exhausted"
  let key := (ctx.id, e₁, e₂)
  if let some cached := (← get).defEqCache.get? key then
    return cached
  let res ← isDefEqUncached env lparams ctx (fuel - 1) e₁ e₂
  modify fun st => { st with defEqCache := st.defEqCache.insert key res }
  return res

partial def isDefEqUncached (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel' : Nat) (e₁ e₂ : VExpr) : CCheckM Bool := do
  -- 1. Quick structural checks (zero WHNF / zero inferType)
  match e₁, e₂ with
  | .sort u₁, .sort u₂ => return checkLevelEq u₁ u₂
  | .const n₁ ls₁, .const n₂ ls₂ =>
      if n₁ == n₂ && checkLevelListEq ls₁ ls₂ then return true
  | .lit l₁, .lit l₂ => return l₁ == l₂
  | .lam d₁ b₁, .lam d₂ b₂ =>
      if ← isDefEqCore env lparams ctx fuel' d₁ d₂ then
        let ctx' ← pushCtx ctx (.cdecl d₁)
        if ← isDefEqCore env lparams ctx' fuel' b₁ b₂ then
          return true
  | .forallE d₁ b₁, .forallE d₂ b₂ =>
      if ← isDefEqCore env lparams ctx fuel' d₁ d₂ then
        let ctx' ← pushCtx ctx (.cdecl d₁)
        if ← isDefEqCore env lparams ctx' fuel' b₁ b₂ then
          return true
  | .proj s₁ i₁ x₁, .proj s₂ i₂ x₂ =>
      if s₁ == s₂ && i₁ == i₂ then
        if ← isDefEqCore env lparams ctx fuel' x₁ x₂ then
          return true
  | _, _ => pure ()
  -- 2. Lazy WHNF (no global delta!)
  let w₁ ← whnfNoDelta env lparams ctx fuel' e₁
  let w₂ ← whnfNoDelta env lparams ctx fuel' e₂
  if w₁ == w₂ then return true
  -- 3. Fast same-head structural match BEFORE proof irrelevance (avoids `isProof` on Types!)
  let (h₁, as₁) := getAppFnArgs w₁
  let (h₂, as₂) := getAppFnArgs w₂
  match h₁, h₂ with
  | .const n₁ ls₁, .const n₂ ls₂ =>
      if n₁ == n₂ && !as₁.isEmpty && as₁.length == as₂.length && checkLevelListEq ls₁ ls₂ then
        if ← isDefEqArgs env lparams ctx fuel' as₁ as₂ then
          return true
  | _, _ => pure ()
  -- 4. Proof irrelevance (short-circuited: skip `w₂` if `w₁` is not a proof!)
  if !cannotBeProof w₁ && !cannotBeProof w₂ then
    if let some p₁ ← isProof env lparams ctx fuel' w₁ then
      if let some p₂ ← isProof env lparams ctx fuel' w₂ then
        if ← isDefEqCore env lparams ctx fuel' p₁ p₂ then
          return true
  -- 5. Lazy height-ordered delta reduction loop
  isDefEqDelta env lparams ctx fuel' w₁ w₂

/-- Unfold one delta step of `name us args`, trying kernel `Nat` literal arithmetic first. -/
partial def stepDelta (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (name : String) (us : List VLevel) (args : List VExpr) : CCheckM (Option VExpr) := do
  if isKernelNatOp name && args.length >= 2 then
    if let some res ← tryReduceNat env lparams ctx fuel name (args.take 2) then
      let rest := args.drop 2
      if rest.isEmpty then return some res
      else return some (← whnfNoDelta env lparams ctx fuel (VExpr.apps res rest))
  match env.unfoldConst? name us with
  | some val => return some (← whnfNoDelta env lparams ctx fuel (VExpr.apps val args))
  | none => return none

/-- Lazy delta loop: compares same-head applications BEFORE unfolding, and otherwise
    unfolds only the higher-height global `defnDecl` one step at a time! -/
partial def isDefEqDelta (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (t₁ t₂ : VExpr) : CCheckM Bool := do
  if t₁ == t₂ then return true
  if fuel == 0 then throw "isDefEqDelta fuel exhausted"
  let fuel' := fuel - 1
  let (f₁, args₁) := getAppFnArgs t₁
  let (f₂, args₂) := getAppFnArgs t₂
  match f₁, f₂ with
  | .const n₁ ls₁, .const n₂ ls₂ =>
      let trans₁ := env.isTransparent n₁
      let trans₂ := env.isTransparent n₂
      if n₁ == n₂ && checkLevelListEq ls₁ ls₂ && args₁.length == args₂.length then
        -- Try comparing arguments first WITHOUT unfolding!
        if ← isDefEqArgs env lparams ctx fuel' args₁ args₂ then
          return true
        if trans₁ then
          -- Arguments didn't match; step both sides and retry
          match (← stepDelta env lparams ctx fuel' n₁ ls₁ args₁),
                (← stepDelta env lparams ctx fuel' n₂ ls₂ args₂) with
          | some w₁, some w₂ =>
              return ← isDefEqDelta env lparams ctx fuel' w₁ w₂
          | _, _ => pure ()
      else if trans₁ && trans₂ then
        let h₁ := env.defnHeights.getD n₁ 0
        let h₂ := env.defnHeights.getD n₂ 0
        if h₁ > h₂ then
          if let some w₁ ← stepDelta env lparams ctx fuel' n₁ ls₁ args₁ then
            return ← isDefEqDelta env lparams ctx fuel' w₁ t₂
        else if h₂ > h₁ then
          if let some w₂ ← stepDelta env lparams ctx fuel' n₂ ls₂ args₂ then
            return ← isDefEqDelta env lparams ctx fuel' t₁ w₂
        else
          match (← stepDelta env lparams ctx fuel' n₁ ls₁ args₁),
                (← stepDelta env lparams ctx fuel' n₂ ls₂ args₂) with
          | some w₁, some w₂ =>
              return ← isDefEqDelta env lparams ctx fuel' w₁ w₂
          | _, _ => pure ()
      else if trans₁ then
        if let some w₁ ← stepDelta env lparams ctx fuel' n₁ ls₁ args₁ then
          return ← isDefEqDelta env lparams ctx fuel' w₁ t₂
      else if trans₂ then
        if let some w₂ ← stepDelta env lparams ctx fuel' n₂ ls₂ args₂ then
          return ← isDefEqDelta env lparams ctx fuel' t₁ w₂
  | .const n₁ ls₁, _ =>
      if env.isTransparent n₁ then
        if let some w₁ ← stepDelta env lparams ctx fuel' n₁ ls₁ args₁ then
          return ← isDefEqDelta env lparams ctx fuel' w₁ t₂
  | _, .const n₂ ls₂ =>
      if env.isTransparent n₂ then
        if let some w₂ ← stepDelta env lparams ctx fuel' n₂ ls₂ args₂ then
          return ← isDefEqDelta env lparams ctx fuel' t₁ w₂
  | _, _ => pure ()
  -- Neither side has an unfoldable head left — handle literals, structural equality, and η!
  isDefEqFinal env lparams ctx fuel' t₁ t₂

/-- Final structural + literal + η comparison after lazy delta exhaustion. -/
partial def isDefEqFinal (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel' : Nat) (w₁ w₂ : VExpr) : CCheckM Bool := do
  if w₁ == w₂ then return true
  -- Direct Nat literal vs Nat.zero / Nat.succ comparison (no ping-pong expansion!)
  match w₁, w₂ with
  | .lit (.natVal n), .const "Nat.zero" _ => return n == 0
  | .const "Nat.zero" _, .lit (.natVal n) => return n == 0
  | .lit (.natVal n), .app (.const "Nat.succ" _) a =>
      if n == 0 then return false
      else return ← isDefEqCore env lparams ctx fuel' (.lit (.natVal (n - 1))) a
  | .app (.const "Nat.succ" _) a, .lit (.natVal n) =>
      if n == 0 then return false
      else return ← isDefEqCore env lparams ctx fuel' a (.lit (.natVal (n - 1)))
  | .lit (.strVal s₁), .lit (.strVal s₂) => return s₁ == s₂
  | .lit (.strVal s), _ =>
      return ← isDefEqCore env lparams ctx fuel' (VExpr.expandStrLit s) w₂
  | _, .lit (.strVal s) =>
      return ← isDefEqCore env lparams ctx fuel' w₁ (VExpr.expandStrLit s)
  | _, _ => pure ()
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
          if ← isDefEqArgs env lparams ctx fuel' args₁ args₂ then
            return true
      tryStructEta env lparams ctx fuel' w₁ w₂
  | .lam d₁ b₁, .lam d₂ b₂ =>
      if ← isDefEqCore env lparams ctx fuel' d₁ d₂ then
        let ctx' ← pushCtx ctx (.cdecl d₁)
        isDefEqCore env lparams ctx' fuel' b₁ b₂
      else return false
  | .forallE d₁ b₁, .forallE d₂ b₂ =>
      if ← isDefEqCore env lparams ctx fuel' d₁ d₂ then
        let ctx' ← pushCtx ctx (.cdecl d₁)
        isDefEqCore env lparams ctx' fuel' b₁ b₂
      else return false
  | .proj s₁ i₁ x₁, .proj s₂ i₂ x₂ =>
      if s₁ == s₂ && i₁ == i₂ then
        isDefEqCore env lparams ctx fuel' x₁ x₂
      else
        tryStructEta env lparams ctx fuel' w₁ w₂
  -- Function η: `fun x => b` vs non-lambda `f`
  | .lam d b, f =>
      let fTy ← whnfFull env lparams ctx fuel' (← inferTypeCore env lparams ctx fuel' f true)
      match fTy with
      | .forallE d' _ =>
          if ← isDefEqCore env lparams ctx fuel' d d' then
            let ctx' ← pushCtx ctx (.cdecl d)
            isDefEqCore env lparams ctx' fuel' b (.app f.lift (.bvar 0))
          else return false
      | _ => return false
  | f, .lam d b =>
      let fTy ← whnfFull env lparams ctx fuel' (← inferTypeCore env lparams ctx fuel' f true)
      match fTy with
      | .forallE d' _ =>
          if ← isDefEqCore env lparams ctx fuel' d d' then
            let ctx' ← pushCtx ctx (.cdecl d)
            isDefEqCore env lparams ctx' fuel' (.app f.lift (.bvar 0)) b
          else return false
      | _ => return false
  | _, _ =>
      tryStructEta env lparams ctx fuel' w₁ w₂

/-- Structure η check: if one side is `c params f₀ ... fₙ` (for a non-`Prop` structure)
    and the other is `s`, check `fᵢ ≡ s.i` for all fields `i`. -/
partial def tryStructEta (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (fuel : Nat) (w₁ w₂ : VExpr) : CCheckM Bool := do
  let checkOne (ctorTerm other : VExpr) : CCheckM Bool := do
    let (fn, args) := getAppFnArgs ctorTerm
    match fn with
    | .const cName us =>
        match env.ctors.get? cName with
        | some cInfo =>
            match cInfo.block.asStructure? with
            | some (t, c) =>
                if checkLevelPos (t.level.inst cInfo.block.lparams us) &&
                   args.length == cInfo.block.params.length + c.fields.length then
                  let oTy ← whnfFull env lparams ctx fuel (← inferTypeCore env lparams ctx fuel other true)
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

def checkTelescope (env : CheckerEnv) (lparams : List String) (ctx : CheckCtx)
    (tys : List VExpr) : CCheckM CheckCtx := do
  let mut c := ctx
  for ty in tys do
    let _ ← ensureSort env lparams c defaultFuel ty
    c ← pushCtx c (.cdecl ty)
  return c

/-- Validate a single `Decl` against `env` (mirroring `ValidExtStep` + `InductiveBlockWF`)
    and return the extended `CheckerEnv`. -/
def checkAndAddDecl (env : CheckerEnv) (d : Decl) : CheckM CheckerEnv := runCCheck do
  match d with
  | .axiomDecl name _ _ =>
      throw s!"user axiom '{name}' is not allowed in ExtendsLean"
  | .quotDecl =>
      if env.hasQuot then throw "quotDecl already added"
      return env.addDecl d
  | .defnDecl name lparams ty val | .opaqueDecl name lparams ty val =>
      if env.containsName name then
        throw s!"duplicate declaration '{name}'"
      if lparams.eraseDups.length != lparams.length then
        throw s!"duplicate level params in '{name}'"
      let emptyCtx : CheckCtx := {}
      let _ ← ensureSort env lparams emptyCtx defaultFuel ty
      let valTy ← inferTypeCore env lparams emptyCtx defaultFuel val
      if !(← isDefEqCore env lparams emptyCtx defaultFuel valTy ty) then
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
      let ctxP ← checkTelescope env block.lparams {} block.params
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
                ctxF ← pushCtx ctxF (.cdecl fty)
            | .recArg targetIdx argTys idxArgs =>
                if targetIdx >= block.types.length then
                  throw s!"constructor '{c.name}' field {j} invalid targetIdx {targetIdx}"
                let _ ← checkTelescope env block.lparams ctxF argTys
                let fty := block.fieldType 0 j (.recArg targetIdx argTys idxArgs)
                let u ← ensureSort envTF block.lparams ctxF defaultFuel fty
                if !checkLevelZero t.level && !checkLevelLe u t.level then
                  throw s!"constructor '{c.name}' rec field {j} universe {repr u} > {repr t.level}"
                ctxF ← pushCtx ctxF (.cdecl fty)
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
                    ctxF ← pushCtx ctxF (.cdecl fty)
              | _ => throw s!"Prop inductive '{t.name}' with ≥2 constructors cannot large-eliminate"
          | _ => throw s!"mutual Prop inductive block cannot large-eliminate"
      return env.addDecl d

/-- Start from Lean 4's verified `Prelude.leanPreludeEnv`. -/
def initLeanEnv : CheckerEnv :=
  CheckerEnv.fromEnv Prelude.leanPreludeEnv

end ConLean.Checker
