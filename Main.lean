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
    let td0 ← IO.monoMsNow
    match trCanonicalDecls env n with
    | .error err =>
        failed := failed ++ [(n.toString, s!"[translate] {err}")]
    | .ok decls =>
        let mut cur := cenv
        let mut err? : Option String := none
        for decl in decls do
          if err?.isNone then
            match Checker.checkAndAddDecl cur decl with
            | .error err => err? := some err
            | .ok cur' => cur := cur'
        match err? with
        | some err =>
            failed := failed ++ [(n.toString, s!"[check] {err.take 300}")]
        | none =>
            cenv := cur
            passed := passed + 1
    let dt := (← IO.monoMsNow) - td0
    if dt >= 2000 then
      IO.println s!"  [slow {dt} ms] {n}"
      (← IO.getStdout).flush
    if (passed + failed.length) % 1000 == 0 then
      IO.println s!"  ... progress {passed + failed.length}/{topo.length} (last: {n})"
      (← IO.getStdout).flush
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

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let runAll := args.isEmpty
  let want (k : String) : Bool := runAll || args.contains k

  let mut ok := true
  if want "neg" || args.contains "fast" then
    ok := (← runNegativeTests) && ok

  if want "big" || args.contains "fast" then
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
      , ``BigExamples.diaconescu_em
      , ``BigExamples.cantor_no_surjection
      , ``BigExamples.knaster_tarski
      , ``BigExamples.myInsertionSort_len
      , ``BigExamples.myInsertionSort_sorted
      , ``BigExamples.myInsertionSort_example
      , ``BigExamples.MyBST.contains_insert_self
      , ``BigExamples.sampleRoseTree
      , ``BigExamples.string_lit_kernel_defeq
      , ``BigExamples.int_add_neg_zero
      , ``BigExamples.bitvec_xor_self_zero
      , ``BigExamples.array_push_length ]
    ok := (← runSuite "ConLean.BigExamples" envBig bigTargets) && ok

  if want "init" then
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
      , `List.mergeSort_perm
      , `Nat.add, `Nat.mul, `Nat.pred, `Nat.sub, `Nat.beq, `Nat.ble
      , `Nat.add_comm, `Nat.add_assoc, `Nat.mul_comm, `Nat.mul_assoc
      , `Nat.gcd_comm, `Nat.div_add_mod, `Nat.pow_add
      , `Int.add_comm, `Int.mul_comm
      , `Array.size_push, `Array.toList_push
      , `Char.ofNat, `UInt8.add_comm, `BitVec.add_comm
      , `String.length_append
      , `Quotient.mk, `Quotient.sound, `Quotient.lift, `Quotient.ind
      , `WellFounded.fix
      , `Classical.propDecidable, `Classical.em, `Classical.byContradiction ]
    ok := (← runSuite "Lean 4 Init Standard Library" envInit initTargets) && ok

  if want "std" then
    let envStd ← importModules #[{ module := `Std.Data.HashMap }, { module := `Std.Data.TreeMap }] {}
    let stdTargets : List Name :=
      [ `Std.HashMap.getElem?_insert_self
      , `Std.TreeMap.getElem?_insert_self ]
    ok := (← runSuite "Lean 4 Std Data Structures" envStd stdTargets) && ok

  if want "self" then
    let envSelf ← importModules #[{ module := `ConLean }] {}
    let selfTargets : List Name :=
      [ `ConLean.VLevel.Equiv.trans
      , `ConLean.VExpr.liftN_zero
      , `ConLean.conLean_implies_bounded
      , `ConLean.unsoundTwoPoly_rejected
      , `ConLean.Tests.evenOdd_mutual_iota
      , `ConLean.GodelWall.conLean_bound1_pure_consistent
      , `ConLean.FiniteUniv.conLeanBoundedDefs_1 ]
    ok := (← runSuite "Self-Hosting ConLean" envSelf selfTargets) && ok

  return if ok then 0 else 1
