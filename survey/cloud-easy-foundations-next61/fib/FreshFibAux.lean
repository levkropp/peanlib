import FibAux
import Mathlib.Tactic.NormNum.NatFib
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
  let src := `Mathlib.Meta.NormNum.isFibAux_zero
  let dst := `Peanlib.FibAux.zero
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Peanlib.Checked.fib_start_zero.exportedNegative {} depsQueue do throwError "PA material export absent"
  unless depPath env `Peanlib.Checked.fib_start_zero.verified {} depsQueue do throwError "PA verified absent"
  unless depPath env `Peanlib.Checked.fib_start_one.exportedNegative {} depsQueue do throwError "other base PA export absent"
  unless depPath env `Peanlib.Checked.fib_start_one.verified {} depsQueue do throwError "other base PA verification absent"
  if depPath env src {} depsQueue then throwError "source theorem used"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println ((toJson rawDeps).compress)
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source mismatch"
  unless rawDeps.isEmpty do throwError "nonzero raw type dependency"
  addDecl (.thmDecl {name := `Peanlib.FibAux.checked_zero, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.FibAux.checked_zero).isEmpty do throwError "raw assignment axes"
#print axioms Peanlib.FibAux.zero
#print axioms Peanlib.FibAux.checked_zero

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Mathlib.Meta.NormNum.isFibAux_one
  let dst := `Peanlib.FibAux.one
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "PA material export absent"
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
  addDecl (.thmDecl {name := `Peanlib.FibAux.checked_one, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.FibAux.checked_one).isEmpty do throwError "raw assignment axes"
#print axioms Peanlib.FibAux.one
#print axioms Peanlib.FibAux.checked_one

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Mathlib.Meta.NormNum.isFibAux_two_mul
  let dst := `Peanlib.FibAux.even
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "PA material export absent"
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
  addDecl (.thmDecl {name := `Peanlib.FibAux.checked_even, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.FibAux.checked_even).isEmpty do throwError "raw assignment axes"
#print axioms Peanlib.FibAux.even
#print axioms Peanlib.FibAux.checked_even

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Mathlib.Meta.NormNum.isFibAux_two_mul_add_one
  let dst := `Peanlib.FibAux.odd
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "PA material export absent"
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
  addDecl (.thmDecl {name := `Peanlib.FibAux.checked_odd, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.FibAux.checked_odd).isEmpty do throwError "raw assignment axes"
#print axioms Peanlib.FibAux.odd
#print axioms Peanlib.FibAux.checked_odd

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Mathlib.Meta.NormNum.isFibAux_two_mul_done
  let dst := `Peanlib.FibAux.evenDone
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "PA material export absent"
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
  addDecl (.thmDecl {name := `Peanlib.FibAux.checked_evenDone, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.FibAux.checked_evenDone).isEmpty do throwError "raw assignment axes"
#print axioms Peanlib.FibAux.evenDone
#print axioms Peanlib.FibAux.checked_evenDone

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Mathlib.Meta.NormNum.isFibAux_two_mul_add_one_done
  let dst := `Peanlib.FibAux.oddDone
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "PA material export absent"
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
  addDecl (.thmDecl {name := `Peanlib.FibAux.checked_oddDone, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.FibAux.checked_oddDone).isEmpty do throwError "raw assignment axes"
#print axioms Peanlib.FibAux.oddDone
#print axioms Peanlib.FibAux.checked_oddDone
