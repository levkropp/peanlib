import Replay
import OddSquareSupport
import Lean.Util.CollectAxioms
namespace Peanlib.Adverse
opaque hidden {k : Nat} (hk : Odd k) : 8 ∣ k ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd hk
theorem saved {k : Nat} (hk : Odd k) : 8 ∣ k ^ 2 - 1 := hidden hk
end Peanlib.Adverse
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
  let env ← getEnv
  let src := "Nat.eight_dvd_sq_sub_one_of_odd".toName
  let hidden := "Peanlib.Adverse.hidden".toName
  let saved := "Peanlib.Adverse.saved".toName
  let some (.opaqueInfo opaqueValue) := env.find? hidden | throwError "opaque alias absent"
  let some (.thmInfo savedValue) := env.find? saved | throwError "saved theorem absent"
  unless savedValue.value.getUsedConstants.contains hidden && !savedValue.value.getUsedConstants.contains src do throwError "not indirect"
  unless opaqueValue.value.getUsedConstants.contains src do throwError "opaque proof not connected"
  IO.println "actual opaque alias carries forbidden source; saved theorem sees alias only"
  Peanlib.GroupAudit.audit "Nat.eight_dvd_sq_sub_one_of_odd" "Peanlib.Adverse.saved" "Mathlib.NumberTheory.Multiplicity" "port" #["propext"] ["Nat.eight_dvd_sq_sub_one_of_odd"] 0
