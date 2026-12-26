import Replay
import OddSquareSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedOddSquarePort
open Peanlib.CheckedOddSquare
theorem int_eight_dvd {k:Int} (hk:intOdd k) : (8:Int)∣Int.pow k 2-1 :=
  intOddSqDvdCF (fun n t h no=>Replay.exportedNegative (fun _ f=>f n t h no)) hk
end Peanlib.CheckedOddSquarePort
namespace Peanlib.CheckedOddSquarePort
open Peanlib.CheckedOddSquare
theorem int_sq_mod_four {x:Int} (h:intOdd x) : Int.pow x 2%4=1 :=
  intOddSqModCF (fun n r h=>Decidable.byContradiction (fun no=>Replay.exportedNegative (fun f _=>no (f n r h)))) h
end Peanlib.CheckedOddSquarePort
namespace Peanlib.CheckedOddSquarePort
open Peanlib.CheckedOddSquare
theorem nat_eight_dvd {k:Nat} (hk:natOdd k) : 8∣Nat.pow k 2-1 :=
  natOddSqDvdCF (fun n t h no=>Replay.exportedNegative (fun _ f=>f n t h no)) hk
end Peanlib.CheckedOddSquarePort
open Lean Meta Elab Command
namespace Peanlib.GroupAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

-- Check every transitive constant in both types and values, including opaque
-- theorem values. This is an audit routine, not part of a theorem proof.
partial def trace (env : Environment) (forbidden : List Name)
    (todo : List Name) (seen : NameSet := {}) (hasPA : Bool := false) : Bool × Bool :=
  match todo with
  | [] => (false, hasPA)
  | n :: rest =>
    if forbidden.contains n then (true, hasPA)
    else if seen.contains n then trace env forbidden rest seen hasPA
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++
            ((c.value? (allowOpaque := true)).map (fun v => v.getUsedConstants.toList)).getD []
      trace env forbidden (next ++ rest) (seen.insert n)
        (hasPA || n == "Replay.exportedNegative".toName)

-- Actual imported module identity plus actual resolved object path. The
-- wrapper supplies private bound directory paths, independent of case data.
def boundModule (rootVariable moduleName : String) : TermElabM Unit := do
  let env ← getEnv
  let module := moduleName.toName
  unless (env.getModuleIdx? module).isSome do throwError "group module not imported"
  let some root ← IO.getEnv rootVariable | throwError "group module path authority missing"
  let expected ← realPathNormalized (modToFilePath (System.FilePath.mk root) module "olean")
  let actual ← realPathNormalized (← findOLean module)
  unless actual == expected do throwError "group module artifact path mismatch"

def audit (sourceName savedName actualSourceModule : String) (mode : String)
    (expectedDeps : Array String) (forbidden : List String) (index : Nat) : TermElabM Unit := do
  let env ← getEnv
  let src := sourceName.toName
  let proof := savedName.toName
  let expectedMod := actualSourceModule.toName
  let some (.thmInfo raw) := env.find? src | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let some sourceModule := env.getModuleIdxFor? src | throwError "unimported source theorem"
  unless env.getModuleIdx? expectedMod == some sourceModule do throwError "actual source module mismatch"
  boundModule "PEANLIB_GROUP_MATHLIB" actualSourceModule
  if mode == "port" then
    unless env.getModuleIdxFor? proof == none do throwError "saved type not newly declared in port module"
  else
    let some idx := env.getModuleIdxFor? proof | throwError "fresh saved theorem is not imported"
    unless env.getModuleIdx? "GroupedExactPort".toName == some idx do throwError "fresh saved theorem module mismatch"
    boundModule "PEANLIB_GROUP_PORT" "GroupedExactPort"
  let some pidx := env.getModuleIdxFor? "Replay.exportedNegative".toName | throwError "missing imported negative replay export"
  unless env.getModuleIdx? "Replay".toName == some pidx do throwError "negative replay module mismatch"
  boundModule "PEANLIB_GROUP_BASELINE" "Replay"
  let (bad, hasPA) := trace env (forbidden.map String.toName) clean.value.getUsedConstants.toList
  if bad then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless hasPA do throwError "negative PA export missing transitively"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == expectedDeps do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type conversion failed"
  if mode == "raw" then
    unless rawDeps.isEmpty do throwError "raw mode contains axiomatic source dependencies"
    let checked := ("Peanlib.GroupAudit.raw_" ++ toString index).toName
    if env.contains checked then throwError "fresh raw theorem already exists"
    addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
    unless (← collectAxioms checked).isEmpty do throwError "raw fresh declaration has axiom"
  else if mode == "normalized" then
    if rawDeps.isEmpty then throwError "normalized mode is not warranted"
    let assignment := Expr.letE "checked".toName raw.type proofExpr (.bvar 0) false
    let .ok _ := Kernel.check env {} assignment | throwError "raw typed assignment rejected"
  else unless mode == "port" do throwError "unknown exact mode"
  IO.println ((toJson (sourceName, rawDeps)).compress)
end Peanlib.GroupAudit
run_cmd liftTermElabM do
  Peanlib.GroupAudit.boundModule "PEANLIB_GROUP_BASELINE" "Replay"
run_cmd liftTermElabM do
  Peanlib.GroupAudit.boundModule "PEANLIB_GROUP_BASELINE" "OddSquareSupport"

run_cmd liftTermElabM do
  Peanlib.GroupAudit.audit "Int.eight_dvd_sq_sub_one_of_odd" "Peanlib.CheckedOddSquarePort.int_eight_dvd" "Mathlib.NumberTheory.Multiplicity" "port" #["propext"] ["Int.eight_dvd_sq_sub_one_of_odd", "Int.sq_mod_four_eq_one_of_odd", "Nat.eight_dvd_sq_sub_one_of_odd"] 0
#print axioms Peanlib.CheckedOddSquarePort.int_eight_dvd

run_cmd liftTermElabM do
  Peanlib.GroupAudit.audit "Int.sq_mod_four_eq_one_of_odd" "Peanlib.CheckedOddSquarePort.int_sq_mod_four" "Mathlib.NumberTheory.Multiplicity" "port" #["propext"] ["Int.eight_dvd_sq_sub_one_of_odd", "Int.sq_mod_four_eq_one_of_odd", "Nat.eight_dvd_sq_sub_one_of_odd"] 1
#print axioms Peanlib.CheckedOddSquarePort.int_sq_mod_four

run_cmd liftTermElabM do
  Peanlib.GroupAudit.audit "Nat.eight_dvd_sq_sub_one_of_odd" "Peanlib.CheckedOddSquarePort.nat_eight_dvd" "Mathlib.NumberTheory.Multiplicity" "port" #["propext"] ["Int.eight_dvd_sq_sub_one_of_odd", "Int.sq_mod_four_eq_one_of_odd", "Nat.eight_dvd_sq_sub_one_of_odd"] 2
#print axioms Peanlib.CheckedOddSquarePort.nat_eight_dvd
