import ConLean.Env

namespace ConLean

/-- Local context entries: either a bound variable `(x : ty)` or a local `let`-binding
    `(x : ty := val)`. -/
inductive LocalDecl where
  | cdecl (ty : VExpr) : LocalDecl
  | ldef (ty : VExpr) (val : VExpr) : LocalDecl
  deriving Repr, DecidableEq, BEq, Hashable

namespace LocalDecl

def type : LocalDecl → VExpr
  | .cdecl ty => ty
  | .ldef ty _ => ty

def value? : LocalDecl → Option VExpr
  | .cdecl _ => none
  | .ldef _ val => some val

end LocalDecl

/-- Local typing context (most recent binder at index 0). -/
abbrev Context := List LocalDecl

namespace Context

/-- Look up the type of `bvar i` in `ctx`, shifted to the outer scope of `ctx`. -/
def lookupType : Context → Nat → Option VExpr
  | [], _ => none
  | d :: _, 0 => some d.type.lift
  | _ :: rest, i + 1 => (lookupType rest i).map VExpr.lift

/-- Look up the optional let-value of `bvar i` in `ctx`, shifted to the outer scope of `ctx`. -/
def lookupVal : Context → Nat → Option VExpr
  | [], _ => none
  | d :: _, 0 => d.value?.map VExpr.lift
  | _ :: rest, i + 1 => (lookupVal rest i).map VExpr.lift

end Context

/-- Compute the recursive calls needed for mutual ι-reduction of `I_t.rec.{recUs}`
    applied to constructor `c` with `params`, `motives`, `minors`, and `fieldArgs`. -/
def buildRecCalls
    (block : MutualInductiveSpec)
    (recUs : List VLevel)
    (params : List VExpr)
    (motives : List VExpr)
    (minors : List VExpr)
    (c : CtorSpec)
    (fieldArgs : List VExpr) : List VExpr :=
  let indLevels := if block.elimToType then recUs.tail else recUs
  let rec instTele (vals : List VExpr) (depth : Nat) : List VExpr → List VExpr
    | [] => []
    | ty :: ts =>
        VExpr.substOuter depth vals (ty.instLevels block.lparams indLevels) ::
          instTele vals (depth + 1) ts
  let rec go (prefixArgs : List VExpr) : List CtorField → List VExpr → List VExpr
    | .nonRec _ :: fs, arg :: args =>
        go (prefixArgs ++ [arg]) fs args
    | .recArg targetIdx argTys idxArgs :: fs, arg :: args =>
        let a := argTys.length
        let vals := params ++ prefixArgs
        let argTys' := instTele vals 0 argTys
        let idxArgs' := idxArgs.map (fun e =>
          VExpr.substOuter a vals (e.instLevels block.lparams indLevels))
        let targetRecName :=
          match block.types[targetIdx]? with
          | some target => target.recName
          | none => ""
        let recPrefix :=
          VExpr.apps (.const targetRecName recUs) (params ++ motives ++ minors)
        let call :=
          VExpr.lams argTys'
            (VExpr.apps (recPrefix.liftN a 0)
              (idxArgs' ++ [VExpr.apps (arg.liftN a 0) (VExpr.bvarRange a)]))
        call :: go (prefixArgs ++ [arg]) fs args
    | _, _ => []
  go [] c.fields fieldArgs

/-- Compute the instantiated type of `.proj structName idx s` for a structure-like
    inductive `(block, c)` instantiated at `(us, params)`. -/
def computeProjType
    (block : MutualInductiveSpec)
    (structName : String)
    (us : List VLevel)
    (params : List VExpr)
    (s : VExpr)
    (idx : Nat)
    (fieldTy : VExpr) : VExpr :=
  let prevProjs := (List.range idx).map (fun j => VExpr.proj structName j s)
  VExpr.substOuter 0 (params ++ prevProjs) (fieldTy.instLevels block.lparams us)

/-! ## Core Lean 4 Typing & Typed Definitional Equality Judgments

Crucially, `IsDefEq` is **typed** (`IsDefEq bound env lparams ctx e₁ e₂ ty`, written
`Γ ⊢ e₁ ≡ e₂ : ty`), matching Mario Carneiro's *The Type Theory of Lean* / `lean4lean`.
Untyped `IsDefEq` combined with `proof_irrel` and `iota` is unsound (it lets an ill-typed
`Prop` recursor eliminate into `Type`, deriving `False`).
-/

mutual

/-- Typing judgment `env; lparams; ctx ⊢ e : ty` (with optional universe bound `bound`). -/
inductive HasType
    (bound : Option Nat) (env : Env) (lparams : List String) :
    Context → VExpr → VExpr → Prop where
  /-- Bound variable lookup. -/
  | bvar {ctx i ty} :
      ctx.lookupType i = some ty →
      HasType bound env lparams ctx (.bvar i) ty

  /-- Universe sort rule: `Sort u : Sort (u + 1)`. -/
  | sort {ctx u} :
      u.Valid bound lparams →
      HasType bound env lparams ctx (.sort u) (.sort (.succ u))

  /-- Universe-polymorphic global constant lookup. -/
  | const {ctx name args info} :
      env.lookupConst name = some info →
      args.length = info.lparams.length →
      (∀ u ∈ args, u.Valid bound lparams) →
      HasType bound env lparams ctx (.const name args) (info.type.instLevels info.lparams args)

  /-- Dependent function application. -/
  | app {ctx f a A B} :
      HasType bound env lparams ctx f (.forallE A B) →
      HasType bound env lparams ctx a A →
      HasType bound env lparams ctx (.app f a) (B.inst a)

  /-- Lambda abstraction. -/
  | lam {ctx A u b B} :
      HasType bound env lparams ctx A (.sort u) →
      HasType bound env lparams (.cdecl A :: ctx) b B →
      HasType bound env lparams ctx (.lam A b) (.forallE A B)

  /-- Dependent product formation with impredicative `Prop` (`imax u v`). -/
  | forallE {ctx A u B v} :
      HasType bound env lparams ctx A (.sort u) →
      HasType bound env lparams (.cdecl A :: ctx) B (.sort v) →
      HasType bound env lparams ctx (.forallE A B) (.sort (.imax u v))

  /-- Local `let`-binding. -/
  | letE {ctx A u v b B} :
      HasType bound env lparams ctx A (.sort u) →
      HasType bound env lparams ctx v A →
      HasType bound env lparams (.ldef A v :: ctx) b B →
      HasType bound env lparams ctx (.letE A v b) (B.inst v)

  /-- Primitive structure projection `.proj structName idx s` for a non-`Prop` structure
      or a subsingleton `Prop` structure (`elimToType = true`). -/
  | proj {ctx structName block t c us params s idx fieldTy projTy} :
      env.lookupStructure structName = some (block, t, c) →
      us.length = block.lparams.length →
      (∀ u ∈ us, u.Valid bound lparams) →
      params.length = block.params.length →
      HasType bound env lparams ctx s (VExpr.apps (.const structName us) params) →
      c.fields[idx]? = some (.nonRec fieldTy) →
      projTy = computeProjType block structName us params s idx fieldTy →
      ((t.level.inst block.lparams us).IsPos ∨ block.elimToType = true) →
      HasType bound env lparams ctx (.proj structName idx s) projTy

  /-- Primitive structure projection `.proj structName idx s` out of a non-subsingleton
      `Prop` structure: permitted ONLY when the projected field itself lives in `Prop`. -/
  | proj_prop {ctx structName block t c us params s idx fieldTy projTy} :
      env.lookupStructure structName = some (block, t, c) →
      us.length = block.lparams.length →
      (∀ u ∈ us, u.Valid bound lparams) →
      params.length = block.params.length →
      HasType bound env lparams ctx s (VExpr.apps (.const structName us) params) →
      c.fields[idx]? = some (.nonRec fieldTy) →
      projTy = computeProjType block structName us params s idx fieldTy →
      HasType bound env lparams ctx projTy .prop →
      HasType bound env lparams ctx (.proj structName idx s) projTy

  /-- Primitive `Nat` literal typing (requires `Nat` declared in `env`). -/
  | natLit {ctx n} :
      env.hasNat = true →
      VLevel.Valid bound lparams .one →
      HasType bound env lparams ctx (.lit (.natVal n)) (.const "Nat" [])

  /-- Primitive `String` literal typing (requires its kernel expansion
      `String.ofList [Char.ofNat c₀, ...]` to have type `String`). -/
  | strLit {ctx s} :
      HasType bound env lparams ctx (VExpr.expandStrLit s) (.const "String" []) →
      HasType bound env lparams ctx (.lit (.strVal s)) (.const "String" [])

  /-- Type conversion via **typed** definitional equality at a sort `Sort u`. -/
  | conv {ctx e A B u} :
      HasType bound env lparams ctx e A →
      IsDefEq bound env lparams ctx A B (.sort u) →
      HasType bound env lparams ctx e B

/-- **Typed** definitional equality `env; lparams; ctx ⊢ e₁ ≡ e₂ : ty`.
    Every rule preserves well-typedness of both sides at `ty`. -/
inductive IsDefEq
    (bound : Option Nat) (env : Env) (lparams : List String) :
    Context → VExpr → VExpr → VExpr → Prop where
  | refl {ctx e ty} :
      HasType bound env lparams ctx e ty →
      IsDefEq bound env lparams ctx e e ty

  | symm {ctx e₁ e₂ ty} :
      IsDefEq bound env lparams ctx e₁ e₂ ty →
      IsDefEq bound env lparams ctx e₂ e₁ ty

  | trans {ctx e₁ e₂ e₃ ty} :
      IsDefEq bound env lparams ctx e₁ e₂ ty →
      IsDefEq bound env lparams ctx e₂ e₃ ty →
      IsDefEq bound env lparams ctx e₁ e₃ ty

  /-- Type conversion on the type of a definitional equality. -/
  | conv {ctx e₁ e₂ A B u} :
      IsDefEq bound env lparams ctx e₁ e₂ A →
      IsDefEq bound env lparams ctx A B (.sort u) →
      IsDefEq bound env lparams ctx e₁ e₂ B

  /-- Universe level equivalence on sorts. -/
  | sort_congr {ctx u₁ u₂} :
      u₁.Valid bound lparams →
      u₂.Valid bound lparams →
      VLevel.Equiv u₁ u₂ →
      IsDefEq bound env lparams ctx (.sort u₁) (.sort u₂) (.sort (.succ u₁))

  /-- Universe level equivalence on constant applications. -/
  | const_congr {ctx name ls₁ ls₂ info} :
      env.lookupConst name = some info →
      ls₁.length = info.lparams.length →
      ls₂.length = info.lparams.length →
      (∀ u ∈ ls₁, u.Valid bound lparams) →
      (∀ u ∈ ls₂, u.Valid bound lparams) →
      VLevel.ListEquiv ls₁ ls₂ →
      IsDefEq bound env lparams ctx
        (.const name ls₁) (.const name ls₂)
        (info.type.instLevels info.lparams ls₁)

  | app_congr {ctx f₁ f₂ a₁ a₂ A B} :
      IsDefEq bound env lparams ctx f₁ f₂ (.forallE A B) →
      IsDefEq bound env lparams ctx a₁ a₂ A →
      IsDefEq bound env lparams ctx (.app f₁ a₁) (.app f₂ a₂) (B.inst a₁)

  | lam_congr {ctx A₁ A₂ u b₁ b₂ B} :
      IsDefEq bound env lparams ctx A₁ A₂ (.sort u) →
      IsDefEq bound env lparams (.cdecl A₁ :: ctx) b₁ b₂ B →
      IsDefEq bound env lparams ctx (.lam A₁ b₁) (.lam A₂ b₂) (.forallE A₁ B)

  | forall_congr {ctx A₁ A₂ u B₁ B₂ v} :
      IsDefEq bound env lparams ctx A₁ A₂ (.sort u) →
      IsDefEq bound env lparams (.cdecl A₁ :: ctx) B₁ B₂ (.sort v) →
      IsDefEq bound env lparams ctx (.forallE A₁ B₁) (.forallE A₂ B₂) (.sort (.imax u v))

  | let_congr {ctx A₁ A₂ u v₁ v₂ b₁ b₂ B} :
      IsDefEq bound env lparams ctx A₁ A₂ (.sort u) →
      IsDefEq bound env lparams ctx v₁ v₂ A₁ →
      IsDefEq bound env lparams (.ldef A₁ v₁ :: ctx) b₁ b₂ B →
      IsDefEq bound env lparams ctx (.letE A₁ v₁ b₁) (.letE A₂ v₂ b₂) (B.inst v₁)

  | proj_congr {ctx structName idx s₁ s₂ sTy ty} :
      IsDefEq bound env lparams ctx s₁ s₂ sTy →
      HasType bound env lparams ctx (.proj structName idx s₁) ty →
      HasType bound env lparams ctx (.proj structName idx s₂) ty →
      IsDefEq bound env lparams ctx (.proj structName idx s₁) (.proj structName idx s₂) ty

  /-- Typed β-reduction: `(fun (_ : A) => b) a ≡ b[a] : B[a]`. -/
  | beta {ctx A u b B a} :
      HasType bound env lparams ctx A (.sort u) →
      HasType bound env lparams (.cdecl A :: ctx) b B →
      HasType bound env lparams ctx a A →
      IsDefEq bound env lparams ctx (.app (.lam A b) a) (b.inst a) (B.inst a)

  /-- Typed ζ-reduction: `(let _ : A := v; b) ≡ b[v] : B[v]`. -/
  | zeta {ctx A u v b B} :
      HasType bound env lparams ctx A (.sort u) →
      HasType bound env lparams ctx v A →
      HasType bound env lparams (.ldef A v :: ctx) b B →
      IsDefEq bound env lparams ctx (.letE A v b) (b.inst v) (B.inst v)

  /-- Typed local δ-reduction: unfolding a local `let`-bound variable. -/
  | ldelta {ctx i ty val} :
      ctx.lookupType i = some ty →
      ctx.lookupVal i = some val →
      IsDefEq bound env lparams ctx (.bvar i) val ty

  /-- Typed global δ-reduction: unfolding a transparent `defnDecl` (never `opaqueDecl`). -/
  | delta {ctx name args info val} :
      env.lookupConst name = some info →
      info.value? = some val →
      args.length = info.lparams.length →
      (∀ u ∈ args, u.Valid bound lparams) →
      IsDefEq bound env lparams ctx
        (.const name args) (val.instLevels info.lparams args)
        (info.type.instLevels info.lparams args)

  /-- Typed η-expansion for functions. -/
  | eta {ctx f A B} :
      HasType bound env lparams ctx f (.forallE A B) →
      IsDefEq bound env lparams ctx f (.lam A (.app f.lift (.bvar 0))) (.forallE A B)

  /-- Proof irrelevance: any two proofs of the same `P : Prop` are definitionally equal at `P`. -/
  | proof_irrel {ctx P p₁ p₂} :
      HasType bound env lparams ctx P .prop →
      HasType bound env lparams ctx p₁ P →
      HasType bound env lparams ctx p₂ P →
      IsDefEq bound env lparams ctx p₁ p₂ P

  /-- Typed Quotient computation rule:
      `Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a) ≡ f a : ty`
      (requires the full `Quot.lift` application—including `h`—to be well-typed!). -/
  | quot_red {ctx u v α r β f h a ty} :
      env.hasQuot = true →
      u.Valid bound lparams →
      v.Valid bound lparams →
      HasType bound env lparams ctx
        (VExpr.apps (.const "Quot.lift" [u, v])
          [α, r, β, f, h, VExpr.apps (.const "Quot.mk" [u]) [α, r, a]]) ty →
      HasType bound env lparams ctx (.app f a) ty →
      IsDefEq bound env lparams ctx
        (VExpr.apps (.const "Quot.lift" [u, v])
          [α, r, β, f, h, VExpr.apps (.const "Quot.mk" [u]) [α, r, a]])
        (.app f a) ty

  /-- Typed mutual ι-reduction for inductive recursors:
      requires BOTH sides to be well-typed at `ty` (blocking ill-typed `Prop` eliminations!). -/
  | iota
      {ctx indName block tIdx t recUs indUs params motives minors idxs}
      {globalCtorIdx : Nat} {c params' fieldArgs minor lhs rhs ty} :
      env.lookupInductive indName = some (block, tIdx, t) →
      recUs.length = block.recLParams.length →
      (∀ u ∈ recUs, u.Valid bound lparams) →
      indUs = (if block.elimToType then recUs.tail else recUs) →
      params.length = block.params.length →
      motives.length = block.types.length →
      minors.length = block.allCtors.length →
      idxs.length = t.indices.length →
      block.allCtors[globalCtorIdx]? = some (tIdx, c) →
      minors[globalCtorIdx]? = some minor →
      params'.length = block.params.length →
      fieldArgs.length = c.fields.length →
      lhs = VExpr.apps (.const t.recName recUs)
        (params ++ motives ++ minors ++ idxs ++
          [VExpr.apps (.const c.name indUs) (params' ++ fieldArgs)]) →
      rhs = VExpr.apps minor
        (fieldArgs ++ buildRecCalls block recUs params motives minors c fieldArgs) →
      HasType bound env lparams ctx lhs ty →
      HasType bound env lparams ctx rhs ty →
      IsDefEq bound env lparams ctx lhs rhs ty

  /-- Typed projection reduction: `(c params f₀ ... fₙ).i ≡ fᵢ : ty`. -/
  | proj_red {ctx structName block t c us params fieldArgs} {idx : Nat} {fi lhs ty} :
      env.lookupStructure structName = some (block, t, c) →
      us.length = block.lparams.length →
      (∀ u ∈ us, u.Valid bound lparams) →
      params.length = block.params.length →
      fieldArgs.length = c.fields.length →
      fieldArgs[idx]? = some fi →
      lhs = VExpr.proj structName idx (VExpr.apps (.const c.name us) (params ++ fieldArgs)) →
      HasType bound env lparams ctx lhs ty →
      HasType bound env lparams ctx fi ty →
      IsDefEq bound env lparams ctx lhs fi ty

  /-- Typed structure η-equality (for non-`Prop` structure-like inductives):
      `s ≡ c params s.0 ... s.(n-1) : S params`. -/
  | struct_eta {ctx structName block t c us params s sTy etaTerm} :
      env.lookupStructure structName = some (block, t, c) →
      us.length = block.lparams.length →
      (∀ u ∈ us, u.Valid bound lparams) →
      params.length = block.params.length →
      (t.level.inst block.lparams us).IsPos →
      sTy = VExpr.apps (.const structName us) params →
      etaTerm = VExpr.apps (.const c.name us)
        (params ++ (List.range c.fields.length).map (fun i => .proj structName i s)) →
      HasType bound env lparams ctx s sTy →
      HasType bound env lparams ctx etaTerm sTy →
      IsDefEq bound env lparams ctx s etaTerm sTy

  /-- `Nat` literal zero reduction: `0 ≡ Nat.zero : Nat`. -/
  | nat_lit_zero {ctx} :
      env.hasNat = true →
      VLevel.Valid bound lparams .one →
      IsDefEq bound env lparams ctx (.lit (.natVal 0)) (.const "Nat.zero" []) (.const "Nat" [])

  /-- `Nat` literal successor reduction: `(n + 1) ≡ Nat.succ n : Nat`. -/
  | nat_lit_succ {ctx n} :
      env.hasNat = true →
      VLevel.Valid bound lparams .one →
      IsDefEq bound env lparams ctx
        (.lit (.natVal (n + 1)))
        (.app (.const "Nat.succ" []) (.lit (.natVal n)))
        (.const "Nat" [])

  /-- `String` literal reduction: `s ≡ String.ofList [Char.ofNat c₀, ...] : String`. -/
  | str_lit_red {ctx s} :
      HasType bound env lparams ctx (VExpr.expandStrLit s) (.const "String" []) →
      IsDefEq bound env lparams ctx (.lit (.strVal s)) (VExpr.expandStrLit s) (.const "String" [])

end

/-! ## Environment Well-Formedness & Valid Extensions of Lean -/

/-- A telescope of types `[T₀, T₁, ..., Tₙ₋₁]` is well-formed in `ctx`,
    returning the extended context with all bindings pushed. -/
inductive TelescopeWF
    (bound : Option Nat) (env : Env) (lparams : List String) :
    Context → List VExpr → Context → Prop where
  | nil {ctx} : TelescopeWF bound env lparams ctx [] ctx
  | cons {ctx ty u rest ctx'} :
      HasType bound env lparams ctx ty (.sort u) →
      TelescopeWF bound env lparams (.cdecl ty :: ctx) rest ctx' →
      TelescopeWF bound env lparams ctx (ty :: rest) ctx'

/-- Every constructor field lives in a universe `≤ t.level` (or `t.level` is semantically `Prop`,
    since `Prop` is impredicative!). Checked in `env.withTypeFormers block` so constructors and
    recursors of `block` are NOT in scope while validating constructors. -/
inductive CtorFieldsWF
    (bound : Option Nat) (env : Env) (block : MutualInductiveSpec) (t : InductiveTypeSpec) :
    Context → Nat → List CtorField → Context → Prop where
  | nil {ctx j} : CtorFieldsWF bound env block t ctx j [] ctx
  | nonRec {ctx j ty u rest ctx'} :
      HasType bound env block.lparams ctx ty (.sort u) →
      (t.level.IsZero ∨ VLevel.Le u t.level) →
      CtorFieldsWF bound env block t (.cdecl ty :: ctx) (j + 1) rest ctx' →
      CtorFieldsWF bound env block t ctx j (.nonRec ty :: rest) ctx'
  | recArg {ctx j targetIdx argTys idxArgs ctxArg ctx'} :
      targetIdx < block.types.length →
      TelescopeWF bound env block.lparams ctx argTys ctxArg →
      (∃ u,
        HasType bound (env.withTypeFormers block) block.lparams ctx
          (block.fieldType 0 j (.recArg targetIdx argTys idxArgs)) (.sort u) ∧
        (t.level.IsZero ∨ VLevel.Le u t.level)) →
      CtorFieldsWF bound env block t
        (.cdecl (block.fieldType 0 j (.recArg targetIdx argTys idxArgs)) :: ctx)
        (j + 1) rest ctx' →
      CtorFieldsWF bound env block t ctx j (.recArg targetIdx argTys idxArgs :: rest) ctx'

/-- Exact semantic subsingleton large-elimination check for a mutual inductive block:
    - If `elimToType = false`: always permitted (motive targets `Prop`).
    - If `elimToType = true`: permitted iff EITHER
      1. Every type in the block has semantically positive level (`t.level.IsPos`, so it can
         NEVER instantiate to `Prop`), OR
      2. The block is a single inductive `[t]` with 0 constructors (e.g. `False`), OR 1
         constructor `c` whose every field is either directly an index variable in
         `c.resultIndices` (e.g. `Eq`, `Acc`) or lives in `Prop` (e.g. `Iff`, `And`). -/
def SubsingletonElimOK (bound : Option Nat) (env : Env) (block : MutualInductiveSpec) : Prop :=
  if !block.elimToType then
    True
  else
    (∀ t ∈ block.types, t.level.IsPos) ∨
    match block.types with
    | [t] =>
        match t.ctors with
        | [] => True
        | [c] =>
            let f := c.fields.length
            ∀ (j : Nat) (field : CtorField),
              c.fields[j]? = some field →
              (.bvar (f - 1 - j) ∈ c.resultIndices) ∨
              (∃ ctxP ctxF,
                TelescopeWF bound env block.lparams [] block.params ctxP ∧
                CtorFieldsWF bound env block t ctxP 0 (c.fields.take j) ctxF ∧
                HasType bound (env.withTypeFormers block) block.lparams ctxF
                  (block.fieldType 0 j field) .prop)
        | _ :: _ :: _ => False
    | _ => False

/-- Well-formedness of a (possibly mutual) inductive block relative to `env`. -/
structure InductiveBlockWF
    (bound : Option Nat) (env : Env) (block : MutualInductiveSpec) : Prop where
  types_nonempty : block.types ≠ []
  lparams_nodup : block.lparams.Nodup
  names_nodup : block.declaredNames.Nodup
  names_fresh : ∀ n ∈ block.declaredNames, env.containsName n = false
  strictly_pos : block.strictlyPositive = true
  params_wf : ∃ ctxP, TelescopeWF bound env block.lparams [] block.params ctxP
  types_wf :
    ∀ t ∈ block.types,
      t.level.Valid bound block.lparams ∧
      (∃ ctxP ctxPI,
        TelescopeWF bound env block.lparams [] block.params ctxP ∧
        TelescopeWF bound env block.lparams ctxP t.indices ctxPI) ∧
      (∀ c ∈ t.ctors,
        c.resultIndices.length = t.indices.length ∧
        (∃ ctxP ctxF,
          TelescopeWF bound env block.lparams [] block.params ctxP ∧
          CtorFieldsWF bound env block t ctxP 0 c.fields ctxF ∧
          HasType bound (env.withTypeFormers block) block.lparams ctxF
            (VExpr.apps (t.constExpr block.lparams)
              (VExpr.bvarRangeShift block.params.length c.fields.length ++ c.resultIndices))
            (.sort t.level)))
  elim_ok : SubsingletonElimOK bound env block

/-- A single valid, conservative kernel extension step (transparent definitions, opaque
    definitions, and strictly positive mutual inductives — NO arbitrary axioms allowed!). -/
inductive ValidExtStep (bound : Option Nat) : Env → Decl → Prop where
  | defn {env name lparams ty val u} :
      env.containsName name = false →
      lparams.Nodup →
      HasType bound env lparams [] ty (.sort u) →
      HasType bound env lparams [] val ty →
      ValidExtStep bound env (.defnDecl name lparams ty val)

  | opaque {env name lparams ty val u} :
      env.containsName name = false →
      lparams.Nodup →
      HasType bound env lparams [] ty (.sort u) →
      HasType bound env lparams [] val ty →
      ValidExtStep bound env (.opaqueDecl name lparams ty val)

  | induct {env block} :
      InductiveBlockWF bound env block →
      ValidExtStep bound env (.inductDecl block)

/-- `ValidExtension bound base env` means `env` is obtained from `base` by a finite sequence
    of valid definitions, opaques, and strictly positive (possibly mutual) inductives. -/
inductive ValidExtension (bound : Option Nat) (base : Env) : Env → Prop where
  | refl : ValidExtension bound base base
  | step {env d} :
      ValidExtension bound base env →
      ValidExtStep bound env d →
      ValidExtension bound base (d :: env)

/-- Valid full Lean 4 environments (unbounded universe hierarchy, extending `leanPreludeEnv`). -/
abbrev ExtendsLean (env : Env) : Prop :=
  ValidExtension none Prelude.leanPreludeEnv env

/-- Valid bounded Lean 4 environments (all universe levels bounded `< k`). -/
abbrev ExtendsLeanBounded (k : Nat) (env : Env) : Prop :=
  ValidExtension (some k) Prelude.leanPreludeEnv env

/-- Valid pure constructive environments (extending `[False]` with NO classical/quotient axioms). -/
abbrev ExtendsPureLean (env : Env) : Prop :=
  ValidExtension none Prelude.pureBaseEnv env

end ConLean
