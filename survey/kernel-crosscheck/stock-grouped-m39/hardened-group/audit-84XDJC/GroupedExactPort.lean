import Replay
import PellGraphHost
import PellRecurrenceSupport
import QuadDifference
import PellSecondSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem xy_succ_succ {a:Nat} (a1:1<a) (n:Nat) : xnClean a a1 (n+2)+xnClean a a1 n=2*a*xnClean a a1 (n+1) ∧ ynClean a a1 (n+2)+ynClean a a1 n=2*a*ynClean a a1 (n+1) := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact secondCF C a a1 n
end Peanlib.CheckedQuadPort
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem xn_succ_succ {a:Nat} (a1:1<a) (n:Nat) : xnClean a a1 (n+2)+xnClean a a1 n=2*a*xnClean a a1 (n+1) := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact (secondCF C a a1 n).1
end Peanlib.CheckedQuadPort
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem yn_succ_succ {a:Nat} (a1:1<a) (n:Nat) : ynClean a a1 (n+2)+ynClean a a1 n=2*a*ynClean a a1 (n+1) := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact (secondCF C a a1 n).2
end Peanlib.CheckedQuadPort
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem xz_succ_succ {a:Nat} (a1:1<a) (n:Nat) : xzClean a a1 (n+2)=Int.ofNat (2*a)*xzClean a a1 (n+1)-xzClean a a1 n := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact (secondIntCF C a a1 n).1
end Peanlib.CheckedQuadPort
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem yz_succ_succ {a:Nat} (a1:1<a) (n:Nat) : yzClean a a1 (n+2)=Int.ofNat (2*a)*yzClean a a1 (n+1)-yzClean a a1 n := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact (secondIntCF C a a1 n).2
end Peanlib.CheckedQuadPort
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem pellZd_succ_succ {a:Nat} (a1:1<a) (n:Nat) : pAdd (pellZdClean a a1 (n+2)) (pellZdClean a a1 n)=pMul ⟨Int.ofNat (2*a),0⟩ (pellZdClean a a1 (n+1)) := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact secondZdCF C a a1 n
end Peanlib.CheckedQuadPort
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
  Peanlib.GroupAudit.boundModule "PEANLIB_GROUP_BASELINE" "PellGraphHost"
run_cmd liftTermElabM do
  Peanlib.GroupAudit.boundModule "PEANLIB_GROUP_BASELINE" "PellRecurrenceSupport"
run_cmd liftTermElabM do
  Peanlib.GroupAudit.boundModule "PEANLIB_GROUP_BASELINE" "QuadDifference"
run_cmd liftTermElabM do
  Peanlib.GroupAudit.boundModule "PEANLIB_GROUP_BASELINE" "PellSecondSupport"

run_cmd liftTermElabM do
  Peanlib.GroupAudit.audit "Pell.xy_succ_succ" "Peanlib.CheckedQuadPort.xy_succ_succ" "Mathlib.NumberTheory.PellMatiyasevic" "port" #[] ["Pell.xy_succ_succ", "Pell.xn_succ_succ", "Pell.yn_succ_succ", "Pell.xz_succ_succ", "Pell.yz_succ_succ", "Pell.pellZd_succ_succ"] 0
#print axioms Peanlib.CheckedQuadPort.xy_succ_succ

run_cmd liftTermElabM do
  Peanlib.GroupAudit.audit "Pell.xn_succ_succ" "Peanlib.CheckedQuadPort.xn_succ_succ" "Mathlib.NumberTheory.PellMatiyasevic" "port" #[] ["Pell.xy_succ_succ", "Pell.xn_succ_succ", "Pell.yn_succ_succ", "Pell.xz_succ_succ", "Pell.yz_succ_succ", "Pell.pellZd_succ_succ"] 1
#print axioms Peanlib.CheckedQuadPort.xn_succ_succ

run_cmd liftTermElabM do
  Peanlib.GroupAudit.audit "Pell.yn_succ_succ" "Peanlib.CheckedQuadPort.yn_succ_succ" "Mathlib.NumberTheory.PellMatiyasevic" "port" #[] ["Pell.xy_succ_succ", "Pell.xn_succ_succ", "Pell.yn_succ_succ", "Pell.xz_succ_succ", "Pell.yz_succ_succ", "Pell.pellZd_succ_succ"] 2
#print axioms Peanlib.CheckedQuadPort.yn_succ_succ

run_cmd liftTermElabM do
  Peanlib.GroupAudit.audit "Pell.xz_succ_succ" "Peanlib.CheckedQuadPort.xz_succ_succ" "Mathlib.NumberTheory.PellMatiyasevic" "port" #[] ["Pell.xy_succ_succ", "Pell.xn_succ_succ", "Pell.yn_succ_succ", "Pell.xz_succ_succ", "Pell.yz_succ_succ", "Pell.pellZd_succ_succ"] 3
#print axioms Peanlib.CheckedQuadPort.xz_succ_succ

run_cmd liftTermElabM do
  Peanlib.GroupAudit.audit "Pell.yz_succ_succ" "Peanlib.CheckedQuadPort.yz_succ_succ" "Mathlib.NumberTheory.PellMatiyasevic" "port" #[] ["Pell.xy_succ_succ", "Pell.xn_succ_succ", "Pell.yn_succ_succ", "Pell.xz_succ_succ", "Pell.yz_succ_succ", "Pell.pellZd_succ_succ"] 4
#print axioms Peanlib.CheckedQuadPort.yz_succ_succ

run_cmd liftTermElabM do
  Peanlib.GroupAudit.audit "Pell.pellZd_succ_succ" "Peanlib.CheckedQuadPort.pellZd_succ_succ" "Mathlib.NumberTheory.PellMatiyasevic" "port" #["propext"] ["Pell.xy_succ_succ", "Pell.xn_succ_succ", "Pell.yn_succ_succ", "Pell.xz_succ_succ", "Pell.yz_succ_succ", "Pell.pellZd_succ_succ"] 5
#print axioms Peanlib.CheckedQuadPort.pellZd_succ_succ
