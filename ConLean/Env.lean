import ConLean.Expr

namespace ConLean

/-- A single field of a constructor in a strictly positive (possibly mutual) inductive family.
    Free variables in scope are the block's `params` followed by all earlier fields
    of the same constructor. -/
inductive CtorField where
  /-- Non-recursive argument `(x : ty)`. None of the block's declared names may occur in `ty`. -/
  | nonRec (ty : VExpr) : CtorField
  /-- Strictly positive recursive argument targeting `block.types[targetIdx]`:
      `(x : ∀ (y₁ : A₁) ... (yₘ : Aₘ), I_{targetIdx} params idx₁ ... idxₖ)`.
      None of the block's declared names may occur in `argTys` or `indices`. -/
  | recArg (targetIdx : Nat) (argTys : List VExpr) (indices : List VExpr) : CtorField
  deriving Repr, DecidableEq, BEq

/-- Specification of one constructor of an inductive type. -/
structure CtorSpec where
  name : String
  fields : List CtorField
  /-- Result index arguments (length = `ind.indices.length`), in scope of `params ++ fields`. -/
  resultIndices : List VExpr
  deriving Repr, DecidableEq, BEq

/-- Specification of one inductive type within a mutual inductive block. -/
structure InductiveTypeSpec where
  name : String
  /-- Index telescope (outermost first, in scope of `block.params`). -/
  indices : List VExpr
  /-- Universe level of this inductive type (`Sort level`). -/
  level : VLevel
  /-- Constructors of this inductive type. -/
  ctors : List CtorSpec
  deriving Repr, DecidableEq, BEq

namespace InductiveTypeSpec

def recName (t : InductiveTypeSpec) : String :=
  t.name ++ ".rec"

def constExpr (t : InductiveTypeSpec) (lparams : List String) : VExpr :=
  .const t.name (lparams.map .param)

def declaredNames (t : InductiveTypeSpec) : List String :=
  t.name :: t.recName :: t.ctors.map (·.name)

end InductiveTypeSpec

/-- Specification of a strictly positive mutual inductive block (single inductives are
    the `types.length = 1` case). All types in a block share `lparams` and `params`,
    matching Lean 4's kernel (`MutualInductiveDecl`). -/
structure MutualInductiveSpec where
  lparams : List String
  /-- Shared parameter telescope (outermost first). -/
  params : List VExpr
  /-- Non-empty list of mutually defined inductive types. -/
  types : List InductiveTypeSpec
  /-- Whether the recursor motives may target an arbitrary `Sort v` (`true`) or only `Prop` (`false`). -/
  elimToType : Bool
  deriving Repr, DecidableEq, BEq

namespace MutualInductiveSpec

/-- Convenience constructor for a single (non-mutual) inductive type. -/
def single
    (name : String) (lparams : List String) (params indices : List VExpr)
    (level : VLevel) (ctors : List CtorSpec) (elimToType : Bool) : MutualInductiveSpec where
  lparams := lparams
  params := params
  types := [{ name, indices, level, ctors }]
  elimToType := elimToType

/-- Pick a fresh universe level parameter name for the recursor motives. -/
def motiveLevelParam (block : MutualInductiveSpec) : String :=
  let rec go (n : Nat) (fuel : Nat) : String :=
    let cand := if n = 0 then "motive_u" else s!"motive_u_{n}"
    match fuel with
    | 0 => cand
    | fuel' + 1 => if cand ∈ block.lparams then go (n + 1) fuel' else cand
  go 0 (block.lparams.length + 1)

/-- Universe parameters of every recursor `I_t.rec` in the block. -/
def recLParams (block : MutualInductiveSpec) : List String :=
  if block.elimToType then block.motiveLevelParam :: block.lparams else block.lparams

/-- Target sort of every recursor motive. -/
def motiveSort (block : MutualInductiveSpec) : VExpr :=
  if block.elimToType then .sort (.param block.motiveLevelParam) else .prop

/-- All constant names introduced by the entire mutual block. -/
def declaredNames (block : MutualInductiveSpec) : List String :=
  block.types.flatMap InductiveTypeSpec.declaredNames

/-- Flat list of `(typeIdx, ctor)` for all constructors across all types in the block. -/
def allCtors (block : MutualInductiveSpec) : List (Nat × CtorSpec) :=
  ((List.range block.types.length).zip block.types).flatMap fun (tIdx, t) =>
    t.ctors.map (fun c => (tIdx, c))

/-- Type of the inductive type former `t` in `block`. -/
def indType (block : MutualInductiveSpec) (t : InductiveTypeSpec) : VExpr :=
  VExpr.foralls block.params (VExpr.foralls t.indices (.sort t.level))

/-- Lift a telescope of types by `shift`, accounting for binders inside the telescope itself
    starting at `baseCutoff`. -/
def liftTelescope (shift baseCutoff : Nat) : List VExpr → List VExpr
  | [] => []
  | ty :: rest => ty.liftN shift baseCutoff :: liftTelescope shift (baseCutoff + 1) rest

/-- Type of a constructor field `f` when `j` earlier fields have already been bound
    after `block.params` (and shifted over `extra` binders sitting between `params` and fields). -/
def fieldType (block : MutualInductiveSpec) (extra j : Nat) : CtorField → VExpr
  | .nonRec ty => ty.liftN extra j
  | .recArg targetIdx argTys idxArgs =>
      let m := argTys.length
      let liftedArgs := liftTelescope extra j argTys
      let liftedIdxs := idxArgs.map (·.liftN extra (j + m))
      let paramVars := VExpr.bvarRangeShift block.params.length (extra + j + m)
      let targetConst :=
        match block.types[targetIdx]? with
        | some t => t.constExpr block.lparams
        | none => .const "" []
      VExpr.foralls liftedArgs (VExpr.apps targetConst (paramVars ++ liftedIdxs))

/-- Types of all fields of a constructor in order. -/
def ctorFieldTypes (block : MutualInductiveSpec) (extra : Nat) (fields : List CtorField) : List VExpr :=
  let rec go (j : Nat) : List CtorField → List VExpr
    | [] => []
    | f :: fs => block.fieldType extra j f :: go (j + 1) fs
  go 0 fields

/-- Full type of constructor `c` belonging to inductive type `t`. -/
def ctorType (block : MutualInductiveSpec) (t : InductiveTypeSpec) (c : CtorSpec) : VExpr :=
  let f := c.fields.length
  let paramVars := VExpr.bvarRangeShift block.params.length f
  let ret := VExpr.apps (t.constExpr block.lparams) (paramVars ++ c.resultIndices)
  VExpr.foralls block.params (VExpr.foralls (block.ctorFieldTypes 0 c.fields) ret)

/-- Type of the `s`-th motive `motive_s` (in scope of `block.params` and `s` earlier motives). -/
def motiveType (block : MutualInductiveSpec) (s : Nat) (t : InductiveTypeSpec) : VExpr :=
  let p := block.params.length
  let k := t.indices.length
  let liftedIdxs := liftTelescope s 0 t.indices
  let majorTy :=
    VExpr.apps (t.constExpr block.lparams) (VExpr.bvarRangeShift p (s + k) ++ VExpr.bvarRange k)
  VExpr.foralls liftedIdxs (.forallE majorTy block.motiveSort)

/-- Induction hypothesis types for all recursive fields of constructor `c`
    at global minor index `m` (after `params`, `T` motives, `m` earlier minors, and `f` fields). -/
def minorIHTypes (numTypes m : Nat) (c : CtorSpec) : List VExpr :=
  let f := c.fields.length
  let rec go (fieldIdx ihCount : Nat) : List CtorField → List VExpr
    | [] => []
    | .nonRec _ :: rest => go (fieldIdx + 1) ihCount rest
    | .recArg targetIdx argTys idxArgs :: rest =>
        let a := argTys.length
        let remainingFields := f - fieldIdx
        let liftExpr (cutoff : Nat) (e : VExpr) : VExpr :=
          (e.liftN (numTypes + m) (fieldIdx + cutoff)).liftN (remainingFields + ihCount) cutoff
        let rec liftArgs (cOff : Nat) : List VExpr → List VExpr
          | [] => []
          | ty :: ts => liftExpr cOff ty :: liftArgs (cOff + 1) ts
        let ihArgTys := liftArgs 0 argTys
        let ihIdxs := idxArgs.map (liftExpr a)
        let fieldVarIdx := (f - 1 - fieldIdx) + ihCount + a
        let fieldApplied := VExpr.apps (.bvar fieldVarIdx) (VExpr.bvarRange a)
        let motiveVarIdx := (numTypes - 1 - targetIdx) + m + f + ihCount + a
        let ihBody := VExpr.apps (.bvar motiveVarIdx) (ihIdxs ++ [fieldApplied])
        VExpr.foralls ihArgTys ihBody :: go (fieldIdx + 1) (ihCount + 1) rest
  go 0 0 c.fields

/-- Type of the `m`-th minor premise for constructor `c` of type `typeIdx`. -/
def minorType (block : MutualInductiveSpec) (m typeIdx : Nat) (c : CtorSpec) : VExpr :=
  let numTypes := block.types.length
  let p := block.params.length
  let f := c.fields.length
  let fieldTys := block.ctorFieldTypes (numTypes + m) c.fields
  let ihTys := minorIHTypes numTypes m c
  let numIHs := ihTys.length
  let motiveIdx := (numTypes - 1 - typeIdx) + m + f + numIHs
  let liftedResIdxs := c.resultIndices.map (fun e => (e.liftN (numTypes + m) f).liftN numIHs 0)
  let ctorConst := VExpr.const c.name (block.lparams.map .param)
  let paramVars := VExpr.bvarRangeShift p (numTypes + m + f + numIHs)
  let fieldVars := VExpr.bvarRangeShift f numIHs
  let ctorApp := VExpr.apps ctorConst (paramVars ++ fieldVars)
  let ret := VExpr.apps (.bvar motiveIdx) (liftedResIdxs ++ [ctorApp])
  VExpr.foralls fieldTys (VExpr.foralls ihTys ret)

/-- Full type of the recursor `t.rec` for type `tIdx` (`t = block.types[tIdx]`). -/
def recType (block : MutualInductiveSpec) (tIdx : Nat) (t : InductiveTypeSpec) : VExpr :=
  let numTypes := block.types.length
  let p := block.params.length
  let k := t.indices.length
  let motives :=
    ((List.range numTypes).zip block.types).map fun (s, ts) => block.motiveType s ts
  let ctors := block.allCtors
  let numMinors := ctors.length
  let minors :=
    ((List.range numMinors).zip ctors).map fun (m, (cTypeIdx, c)) =>
      block.minorType m cTypeIdx c
  let liftedIndices := liftTelescope (numTypes + numMinors) 0 t.indices
  let majorTy :=
    VExpr.apps (t.constExpr block.lparams)
      (VExpr.bvarRangeShift p (numTypes + numMinors + k) ++ VExpr.bvarRange k)
  let ret :=
    VExpr.apps (.bvar ((numTypes - 1 - tIdx) + numMinors + k + 1)) (VExpr.bvarRange (k + 1))
  VExpr.foralls block.params
    (VExpr.foralls motives
      (VExpr.foralls minors
        (VExpr.foralls liftedIndices
          (.forallE majorTy ret))))

/-- Strict positivity & non-self-reference check across ALL declared names of the block
    (all type formers, all constructors, and all recursors). Also checks every `recArg`'s
    `targetIdx` is in bounds. -/
def strictlyPositive (block : MutualInductiveSpec) : Bool :=
  let banned := block.declaredNames
  let ok (e : VExpr) := !e.containsAnyConst banned
  let numTypes := block.types.length
  block.params.all ok &&
  block.types.all fun t =>
    t.indices.all ok &&
    t.ctors.all fun c =>
      c.resultIndices.all ok &&
      c.fields.all fun
        | .nonRec ty => ok ty
        | .recArg targetIdx argTys idxs =>
            targetIdx < numTypes && argTys.all ok && idxs.all ok

/-- Check whether `block` is a structure-like inductive (single type, 0 indices,
    1 constructor, all fields non-recursive). Returns `(t, c)` if so. -/
def asStructure? (block : MutualInductiveSpec) : Option (InductiveTypeSpec × CtorSpec) :=
  match block.types with
  | [t] =>
      if t.indices.isEmpty then
        match t.ctors with
        | [c] =>
            if c.fields.all (fun | .nonRec _ => true | .recArg _ _ _ => false) then
              some (t, c)
            else none
        | _ => none
      else none
  | _ => none

end MutualInductiveSpec

/-- Global declarations in a Lean 4 environment. -/
inductive Decl where
  /-- Axiom declaration (only permitted for Lean's 3 standard axioms in `LeanPrelude`). -/
  | axiomDecl (name : String) (lparams : List String) (type : VExpr) : Decl
  /-- Transparent definition / theorem (unfolds via δ-reduction). -/
  | defnDecl (name : String) (lparams : List String) (type value : VExpr) : Decl
  /-- Opaque declaration (checked with a witness `value : type`, does NOT δ-reduce). -/
  | opaqueDecl (name : String) (lparams : List String) (type value : VExpr) : Decl
  /-- Built-in Quotient primitive (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`). -/
  | quotDecl : Decl
  /-- Strictly positive (possibly mutual) inductive family. -/
  | inductDecl (block : MutualInductiveSpec) : Decl
  deriving Repr, DecidableEq, BEq

/-- A Lean environment is a list of declarations (most recent at the head). -/
abbrev Env := List Decl

/-- Information returned when looking up a constant in an environment. -/
structure ConstInfo where
  lparams : List String
  type : VExpr
  /-- Optional unfolding body (`some val` for `defnDecl`; `none` for `opaqueDecl`/axioms/etc.). -/
  value? : Option VExpr := none
  deriving Repr, DecidableEq, BEq

namespace QuotSpec

/-- `Quot.{u} : ∀ (α : Sort u), (α → α → Prop) → Sort u` -/
def quotType : VExpr :=
  .forallE (.sort (.param "u"))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
      (.sort (.param "u")))

/-- `Quot.mk.{u} : ∀ (α : Sort u) (r : α → α → Prop) (a : α), Quot.{u} α r` -/
def quotMkType : VExpr :=
  .forallE (.sort (.param "u"))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
      (.forallE (.bvar 1)
        (VExpr.apps (.const "Quot" [.param "u"]) [.bvar 2, .bvar 1])))

/-- `Quot.lift.{u, v} : ∀ (α : Sort u) (r : α → α → Prop) (β : Sort v) (f : α → β),
      (∀ (a b : α), r a b → Eq.{v} β (f a) (f b)) → Quot.{u} α r → β` -/
def quotLiftType : VExpr :=
  .forallE (.sort (.param "u"))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
      (.forallE (.sort (.param "v"))
        (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE
            (.forallE (.bvar 3)
              (.forallE (.bvar 4)
                (.forallE (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0])
                  (VExpr.apps (.const "Eq" [.param "v"])
                    [.bvar 4, .app (.bvar 3) (.bvar 2), .app (.bvar 3) (.bvar 1)]))))
            (.forallE (VExpr.apps (.const "Quot" [.param "u"]) [.bvar 4, .bvar 3])
              (.bvar 3))))))

/-- `Quot.ind.{u} : ∀ (α : Sort u) (r : α → α → Prop) (β : Quot.{u} α r → Prop),
      (∀ (a : α), β (Quot.mk.{u} α r a)) → ∀ (q : Quot.{u} α r), β q` -/
def quotIndType : VExpr :=
  .forallE (.sort (.param "u"))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
      (.forallE (.forallE (VExpr.apps (.const "Quot" [.param "u"]) [.bvar 1, .bvar 0]) .prop)
        (.forallE
          (.forallE (.bvar 2)
            (.app (.bvar 1) (VExpr.apps (.const "Quot.mk" [.param "u"]) [.bvar 3, .bvar 2, .bvar 0])))
          (.forallE (VExpr.apps (.const "Quot" [.param "u"]) [.bvar 3, .bvar 2])
            (.app (.bvar 2) (.bvar 0))))))

def lookup (name : String) : Option ConstInfo :=
  match name with
  | "Quot" => some ⟨["u"], quotType, none⟩
  | "Quot.mk" => some ⟨["u"], quotMkType, none⟩
  | "Quot.lift" => some ⟨["u", "v"], quotLiftType, none⟩
  | "Quot.ind" => some ⟨["u"], quotIndType, none⟩
  | _ => none

def names : List String := ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]

end QuotSpec

namespace Decl

/-- All constant names introduced by a declaration. -/
def declaredNames : Decl → List String
  | .axiomDecl name _ _ => [name]
  | .defnDecl name _ _ _ => [name]
  | .opaqueDecl name _ _ _ => [name]
  | .quotDecl => QuotSpec.names
  | .inductDecl block => block.declaredNames

/-- Look up a constant name within a single declaration. -/
def lookupConst (d : Decl) (name : String) : Option ConstInfo :=
  match d with
  | .axiomDecl n lps ty => if n == name then some ⟨lps, ty, none⟩ else none
  | .defnDecl n lps ty val => if n == name then some ⟨lps, ty, some val⟩ else none
  | .opaqueDecl n lps ty _ => if n == name then some ⟨lps, ty, none⟩ else none
  | .quotDecl => QuotSpec.lookup name
  | .inductDecl block =>
      let rec go (tIdx : Nat) : List InductiveTypeSpec → Option ConstInfo
        | [] => none
        | t :: rest =>
            if t.name == name then
              some ⟨block.lparams, block.indType t, none⟩
            else if t.recName == name then
              some ⟨block.recLParams, block.recType tIdx t, none⟩
            else
              match t.ctors.find? (fun c => c.name == name) with
              | some c => some ⟨block.lparams, block.ctorType t c, none⟩
              | none => go (tIdx + 1) rest
      go 0 block.types

end Decl

namespace Env

/-- Look up a constant in an environment. -/
def lookupConst : Env → String → Option ConstInfo
  | [], _ => none
  | d :: rest, name =>
      match d.lookupConst name with
      | some info => some info
      | none => lookupConst rest name

/-- Look up an inductive type `(block, typeIdx, typeSpec)` by its type former name. -/
def lookupInductive : Env → String → Option (MutualInductiveSpec × Nat × InductiveTypeSpec)
  | [], _ => none
  | .inductDecl block :: rest, name =>
      let rec findIn (idx : Nat) : List InductiveTypeSpec → Option (Nat × InductiveTypeSpec)
        | [] => none
        | t :: ts => if t.name == name then some (idx, t) else findIn (idx + 1) ts
      match findIn 0 block.types with
      | some (idx, t) => some (block, idx, t)
      | none => lookupInductive rest name
  | _ :: rest, name => lookupInductive rest name

/-- Look up a structure-like inductive `(block, typeSpec, ctorSpec)` by its name. -/
def lookupStructure (env : Env) (name : String) :
    Option (MutualInductiveSpec × InductiveTypeSpec × CtorSpec) :=
  match env.lookupInductive name with
  | some (block, _, _) =>
      match block.asStructure? with
      | some (t, c) => some (block, t, c)
      | none => none
  | none => none

/-- Extend `env` with ONLY the type formers of `block` (exposing no constructors or recursors).
    Used when type-checking constructor fields and result indices of `block`. -/
def withTypeFormers (env : Env) (block : MutualInductiveSpec) : Env :=
  (block.types.map fun t => .axiomDecl t.name block.lparams (block.indType t)) ++ env

/-- Check whether a constant name is already declared in `env`. -/
def containsName (env : Env) (name : String) : Bool :=
  (env.lookupConst name).isSome

/-- Check whether `quotDecl` has been added to `env`. -/
def hasQuot : Env → Bool
  | [] => false
  | .quotDecl :: _ => true
  | _ :: rest => hasQuot rest

/-- Check whether `Nat` with `Nat.zero` and `Nat.succ` is declared in `env`. -/
def hasNat (env : Env) : Bool :=
  env.containsName "Nat" && env.containsName "Nat.zero" && env.containsName "Nat.succ"

end Env

/-! ## Lean 4's Standard Prelude and Three Foundational Axioms -/

namespace Prelude

/-- `inductive False : Prop` -/
def falseBlock : MutualInductiveSpec :=
  MutualInductiveSpec.single "False" [] [] [] .zero [] true

/-- `inductive Iff (a b : Prop) : Prop | intro (mp : a → b) (mpr : b → a)` -/
def iffBlock : MutualInductiveSpec :=
  MutualInductiveSpec.single "Iff" [] [.prop, .prop] [] .zero
    [{ name := "Iff.intro"
     , fields :=
         [ .nonRec (VExpr.arrow (.bvar 1) (.bvar 0))
         , .nonRec (VExpr.arrow (.bvar 1) (.bvar 2)) ]
     , resultIndices := [] }]
    true -- Both fields (`a → b`, `b → a`) are in `Prop`, so `Iff` is a subsingleton!

/-- `inductive Eq.{u} {α : Sort u} (a : α) : α → Prop | refl : Eq a a` -/
def eqBlock : MutualInductiveSpec :=
  MutualInductiveSpec.single "Eq" ["u"] [.sort (.param "u"), .bvar 0] [.bvar 1] .zero
    [{ name := "Eq.refl"
     , fields := []
     , resultIndices := [.bvar 0] }]
    true

/-- `inductive Nonempty.{u} (α : Sort u) : Prop | intro (val : α)` -/
def nonemptyBlock : MutualInductiveSpec :=
  MutualInductiveSpec.single "Nonempty" ["u"] [.sort (.param "u")] [] .zero
    [{ name := "Nonempty.intro"
     , fields := [.nonRec (.bvar 0)]
     , resultIndices := [] }]
    false

/-- `inductive Nat : Type 0 | zero : Nat | succ (n : Nat) : Nat` -/
def natBlock : MutualInductiveSpec :=
  MutualInductiveSpec.single "Nat" [] [] [] .one
    [ { name := "Nat.zero", fields := [], resultIndices := [] }
    , { name := "Nat.succ", fields := [.recArg 0 [] []], resultIndices := [] } ]
    true

/-- Lean 4 standard axiom 1:
    `axiom propext : ∀ (a b : Prop), Iff a b → Eq.{1} Prop a b` -/
def propextDecl : Decl :=
  .axiomDecl "propext" []
    (.forallE .prop
      (.forallE .prop
        (.forallE (VExpr.apps (.const "Iff" []) [.bvar 1, .bvar 0])
          (VExpr.apps (.const "Eq" [.one]) [.prop, .bvar 2, .bvar 1]))))

/-- Lean 4 standard axiom 2:
    `axiom Quot.sound.{u} : ∀ (α : Sort u) (r : α → α → Prop) (a b : α),
        r a b → Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b)` -/
def quotSoundDecl : Decl :=
  .axiomDecl "Quot.sound" ["u"]
    (.forallE (.sort (.param "u"))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) .prop))
        (.forallE (.bvar 1)
          (.forallE (.bvar 2)
            (.forallE (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0])
              (VExpr.apps (.const "Eq" [.param "u"])
                [ VExpr.apps (.const "Quot" [.param "u"]) [.bvar 4, .bvar 3]
                , VExpr.apps (.const "Quot.mk" [.param "u"]) [.bvar 4, .bvar 3, .bvar 2]
                , VExpr.apps (.const "Quot.mk" [.param "u"]) [.bvar 4, .bvar 3, .bvar 1] ]))))))

/-- Lean 4 standard axiom 3:
    `axiom Classical.choice.{u} : ∀ (α : Sort u), Nonempty.{u} α → α` -/
def classicalChoiceDecl : Decl :=
  .axiomDecl "Classical.choice" ["u"]
    (.forallE (.sort (.param "u"))
      (.forallE (.app (.const "Nonempty" [.param "u"]) (.bvar 0))
        (.bvar 1)))

/-- Minimal constructive base environment containing only `False` (no classical axioms). -/
def pureBaseEnv : Env :=
  [.inductDecl falseBlock]

/-- Lean 4's standard foundational environment:
    `False`, `Iff`, `Eq`, `Nonempty`, `Nat`, `Quot` primitives, plus the 3 standard axioms
    `propext`, `Quot.sound`, and `Classical.choice` (newest declarations at head). -/
def leanPreludeEnv : Env :=
  [ classicalChoiceDecl
  , quotSoundDecl
  , propextDecl
  , .quotDecl
  , .inductDecl natBlock
  , .inductDecl nonemptyBlock
  , .inductDecl eqBlock
  , .inductDecl iffBlock
  , .inductDecl falseBlock ]

end Prelude
end ConLean
