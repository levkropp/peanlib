import ListHeadWitness
import Mathlib.Algebra.BigOperators.Group.List.Basic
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
  let src := `List.headI_mul_tail_prod_of_ne_nil
  let dst := `Peanlib.ListHeadWitness.exact_headI_mul_tail_prod_of_ne_nil
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full actual PA graph absent"
  if depPath env src {} depsQueue then throwError "original theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual original source type mismatch"
  unless rawDeps.isEmpty do throwError "raw source dependencies nonempty"
  let checked := dst ++ `freshRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHeadWitness.exact_headI_mul_tail_prod_of_ne_nil
