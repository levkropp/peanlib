import FiniteApproxSemantic
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:= {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Rat.finite_rat_abs_sub_lt_one_div_den_sq
  let eqName := `Peanlib.CloudFiniteRatApproxRecovery.semantic
  let target := `Peanlib.CloudFiniteRatApproxRecovery.codedTarget
  let sourceProof := `Peanlib.CloudFiniteRatApproxRecovery.sourceProof
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.CloudFiniteRatApproxRecovery.RawTarget) | throwError "raw type mismatch"
  let equivType := mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.CloudFiniteRatApproxRecovery.CodedTarget)
  let .ok true := Kernel.isDefEq env {} equivType eq.type | throwError "raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `_checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  let .ok _ := Kernel.check env {} (Expr.letE `_sourceProof raw.type (mkConst sourceProof) (.bvar 0) false) | throwError "raw theorem typed assignment rejected"
  let some (.thmInfo sp) := env.find? sourceProof | throwError "missing native theorem proof"
  if sourceOccurs env src (eq.type.getUsedConstants.toList ++ eq.value.getUsedConstants.toList) then throwError "source occurs in equivalence"
  if sourceOccurs env src (sp.type.getUsedConstants.toList ++ sp.value.getUsedConstants.toList) then throwError "source occurs in proof"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  for direction in [`Peanlib.CloudFiniteRatApproxRecovery.rawToCoded,`Peanlib.CloudFiniteRatApproxRecovery.codedToRaw] do
    let some decl := env.find? direction | throwError "missing semantic direction"
    if sourceOccurs env src (decl.type.getUsedConstants.toList ++ ((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []) then throwError "source occurs in direction"
  let some (.thmInfo coded) := env.find? target | throwError "missing coded theorem"
  for root in [`Replay.exportedNegative,`Replay.verified] do
    unless sourceOccurs env root coded.value.getUsedConstants.toList do throwError "actual PA target proof not reached"
    unless sourceOccurs env root sp.value.getUsedConstants.toList do throwError "native source proof not linked to actual PA graph"
  unless sourceOccurs env `Peanlib.CloudFiniteRatApproxRecovery.codedToRaw sp.value.getUsedConstants.toList do throwError "actual coded-to-raw direction absent"
  unless sourceOccurs env target sp.value.getUsedConstants.toList do throwError "actual coded target absent"
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless rawDeps.size == 3 && rawDeps.contains "propext" && rawDeps.contains "Classical.choice" && rawDeps.contains "Quot.sound" do throwError "unexpected raw type dependency set"
  unless eqDeps.size == 3 && eqDeps.contains "propext" && eqDeps.contains "Classical.choice" && eqDeps.contains "Quot.sound" do throwError "unexpected semantic interpretation trust"
  unless codedDeps.isEmpty do throwError "coded theorem has axiom dependencies"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
  IO.println "fresh raw source proof typed assignment accepted; actual zero-axiom PA coded target and coded-to-raw proof reached"
#print axioms Peanlib.CloudFiniteRatApproxRecovery.semantic
#print axioms Peanlib.CloudFiniteRatApproxRecovery.codedTarget
#print axioms Peanlib.CloudFiniteRatApproxRecovery.rawToCoded
#print axioms Peanlib.CloudFiniteRatApproxRecovery.codedToRaw
#print axioms Peanlib.CloudFiniteRatApproxRecovery.sourceProof
