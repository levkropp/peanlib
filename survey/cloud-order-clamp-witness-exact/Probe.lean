import ClampWitnessDraft
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
partial def reachable (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n::rest =>
    if seen.contains n then reachable env rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      reachable env (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let rows : Array (Name × Name) := #[(`Set.projIci_of_le, `Peanlib.CloudClampWitness.lowOfLE),(`Set.projIic_of_le, `Peanlib.CloudClampWitness.highOfLE),(`Set.projIcc_of_le_left, `Peanlib.CloudClampWitness.clampOfLELeft),(`Set.projIcc_of_right_le, `Peanlib.CloudClampWitness.clampOfRightLE),(`Set.projIci_self, `Peanlib.CloudClampWitness.lowSelf),(`Set.projIic_self, `Peanlib.CloudClampWitness.highSelf),(`Set.projIcc_left, `Peanlib.CloudClampWitness.clampLeft),(`Set.projIcc_right, `Peanlib.CloudClampWitness.clampRight),(`Set.projIci_eq_self, `Peanlib.CloudClampWitness.lowEqSelf),(`Set.projIic_eq_self, `Peanlib.CloudClampWitness.highEqSelf),(`Set.projIcc_eq_left, `Peanlib.CloudClampWitness.clampEqLeft),(`Set.projIcc_eq_right, `Peanlib.CloudClampWitness.clampEqRight),(`Set.projIci_of_mem, `Peanlib.CloudClampWitness.lowOfMem),(`Set.projIic_of_mem, `Peanlib.CloudClampWitness.highOfMem),(`Set.projIcc_of_mem, `Peanlib.CloudClampWitness.clampOfMem),(`Set.projIci_coe, `Peanlib.CloudClampWitness.lowCoe),(`Set.projIic_coe, `Peanlib.CloudClampWitness.highCoe),(`Set.projIcc_val, `Peanlib.CloudClampWitness.clampVal),(`Set.projIci_surjective, `Peanlib.CloudClampWitness.lowSurjective),(`Set.projIic_surjective, `Peanlib.CloudClampWitness.highSurjective),(`Set.projIcc_surjective, `Peanlib.CloudClampWitness.clampSurjective),(`Set.IciExtend_of_le, `Peanlib.CloudClampWitness.lowExtendLE),(`Set.IicExtend_of_le, `Peanlib.CloudClampWitness.highExtendLE),(`Set.IccExtend_of_le_left, `Peanlib.CloudClampWitness.clampExtendLeft),(`Set.IccExtend_of_right_le, `Peanlib.CloudClampWitness.clampExtendRight),(`Set.IciExtend_of_mem, `Peanlib.CloudClampWitness.lowExtendMem),(`Set.IicExtend_of_mem, `Peanlib.CloudClampWitness.highExtendMem),(`Set.IccExtend_of_mem, `Peanlib.CloudClampWitness.clampExtendMem)]
  for (source,proof) in rows do
    let some (.thmInfo raw) := env.find? source | throwError "actual source missing {source}"
    let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing {proof}"
    let deps := reachable env [proof]
    let forbidden := rows.filter (fun s => deps.contains s.1)
    let root := deps.contains `Replay.verified && deps.contains `Replay.arithmetic
    let saved := (← collectAxioms proof).map Name.toString
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    if raw.levelParams.length != clean.levelParams.length then
      IO.println (toJson (source.toString,proof.toString,"universe arity mismatch",rawDeps,saved,root,forbidden.map (fun p=>p.1.toString))).compress
    else
      let lv := raw.levelParams.map Level.param
      let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
      let result := match Kernel.isDefEq env {} raw.type cleanType with
        | .ok true => "defeq"
        | .ok false => "type mismatch"
        | .error _ => "kernel error"
      IO.println (toJson (source.toString,proof.toString,result,rawDeps,saved,root,forbidden.map (fun p=>p.1.toString))).compress

