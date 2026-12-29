import ShortlexPorts
import Mathlib.Data.List.Shortlex
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def depPath (env : Environment) (target : Name) (seen : NameSet) (queue : List Name) : Bool :=
  match queue with
  | [] => false
  | n :: ns =>
    if n == target then true
    else if seen.contains n then depPath env target seen ns
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v => v.getUsedConstants.toList)).getD []
      depPath env target (seen.insert n) (next ++ ns)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.Shortlex.trichotomous
  let dst := `Peanlib.ShortlexPorts.trich
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.arithmetic {} depsQueue do throwError "PA material export absent"
  unless depPath env `Replay.verified {} depsQueue do throwError "PA verified absent"
  if depPath env src {} depsQueue then throwError "source theorem used"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println ((toJson rawDeps).compress)
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source mismatch"
  unless rawDeps.isEmpty do throwError "nonzero raw type dependency"
  addDecl (.thmDecl {name := `Peanlib.ShortlexPorts.checked_trich, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.ShortlexPorts.checked_trich).isEmpty do throwError "raw assignment axes"
#print axioms Peanlib.ShortlexPorts.trich
#print axioms Peanlib.ShortlexPorts.checked_trich

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.Shortlex.asymm
  let dst := `Peanlib.ShortlexPorts.asymm
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.arithmetic {} depsQueue do throwError "PA material export absent"
  unless depPath env `Replay.verified {} depsQueue do throwError "PA verified absent"
  if depPath env src {} depsQueue then throwError "source theorem used"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println ((toJson rawDeps).compress)
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source mismatch"
  unless rawDeps.isEmpty do throwError "nonzero raw type dependency"
  addDecl (.thmDecl {name := `Peanlib.ShortlexPorts.checked_asymm, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.ShortlexPorts.checked_asymm).isEmpty do throwError "raw assignment axes"
#print axioms Peanlib.ShortlexPorts.asymm
#print axioms Peanlib.ShortlexPorts.checked_asymm
