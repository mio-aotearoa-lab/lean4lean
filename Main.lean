import ConLean.Bridge
import ConLean.BigExamples
import ConLean.Tests

open Lean ConLean ConLean.Bridge

def runSuite (label : String) (env : Lean.Environment) (targets : List Name) : IO Bool := do
  let topo := collectDepsTopo env targets
  IO.println s!"=== {label} ({targets.length} targets, {topo.length} transitive declarations) ==="
  (← IO.getStdout).flush
  let mut cenv := Checker.initLeanEnv
  let mut passed := 0
  let mut failed : List (String × String) := []
  let tStart ← IO.monoMsNow
  for n in topo do
    match trCanonicalDecl env n with
    | .error err =>
        failed := failed ++ [(n.toString, s!"[translate] {err}")]
    | .ok decl =>
        match Checker.checkAndAddDecl cenv decl with
        | .error err =>
            failed := failed ++ [(n.toString, s!"[check] {err.take 200}")]
        | .ok cenv' =>
            cenv := cenv'
            passed := passed + 1
  let elapsed := (← IO.monoMsNow) - tStart
  IO.println s!"Result: {passed}/{topo.length} PASSED, {failed.length} FAILED ({elapsed} ms)"
  for (n, e) in failed.take 25 do
    IO.println s!"  FAIL {n}: {e}"
  if failed.length > 25 then
    IO.println s!"  ... and {failed.length - 25} more failures"
  (← IO.getStdout).flush
  return failed.isEmpty

def runNegativeTests : IO Bool := do
  IO.println "=== Negative / Exploit Rejection Tests ==="
  let cases : List (String × Decl) :=
    [ ("unsoundTwoPoly (Two.{u} : Sort u with elimToType)", .inductDecl unsoundTwoPolyBlock)
    , ("unsoundNonempty (Nonempty with elimToType)", .inductDecl Tests.unsoundNonemptyBlock)
    , ("unsoundNegative ((Bad → False) → Bad)", .inductDecl Tests.unsoundNegativeBlock)
    , ("arbitrary user axiom (axiom boom : False)", .axiomDecl "boom" [] (.const "False" [])) ]
  let mut ok := true
  for (label, decl) in cases do
    match Checker.checkAndAddDecl Checker.initLeanEnv decl with
    | .error err =>
        IO.println s!"  REJECTED (expected): {label} -> {err}"
    | .ok _ =>
        IO.println s!"  ERROR (unexpectedly accepted!): {label}"
        ok := false
  (← IO.getStdout).flush
  return ok

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let ok0 ← runNegativeTests

  let envBig ← importModules #[{ module := `ConLean.BigExamples }] {}
  let bigTargets : List Name :=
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
  let ok1 ← runSuite "ConLean.BigExamples" envBig bigTargets

  let envInit ← importModules #[{ module := `Init }] {}
  let initTargets : List Name :=
    [ `id, `Function.comp, `flip
    , `not_false, `absurd, `mt
    , `And.left, `And.right, `And.intro, `Iff.mp, `Iff.mpr, `Iff.refl, `Iff.symm, `Iff.trans
    , `Or.symm, `Or.elim
    , `Eq.symm, `Eq.trans, `Eq.subst, `congrArg, `congrFun, `congr, `funext
    , `Prod.fst, `Prod.snd, `Prod.mk.injEq
    , `Sigma.fst, `Sigma.snd
    , `Sum.inl, `Sum.inr
    , `Option.getD, `Option.map
    , `Bool.not, `Bool.and, `Bool.or
    , `List.length, `List.append, `List.map, `List.reverse, `List.reverse_reverse
    , `Nat.add, `Nat.mul, `Nat.pred, `Nat.sub, `Nat.beq, `Nat.ble
    , `Nat.add_comm, `Nat.add_assoc, `Nat.mul_comm, `Nat.mul_assoc
    , `Quotient.mk, `Quotient.sound, `Quotient.lift, `Quotient.ind
    , `WellFounded.fix
    , `Classical.propDecidable, `Classical.em, `Classical.byContradiction ]
  let ok2 ← runSuite "Lean 4 Init Standard Library" envInit initTargets

  return if ok0 && ok1 && ok2 then 0 else 1
