import CompResidual
open Lean Elab Command
run_cmd liftTermElabM do
 let env←getEnv
 let root:=`Peanlib.ComputationResidualDraft
 let pairs : List (Name × String) := [
 (`Computation.Mem.left_unique,"leftUnique"),(`Computation.results_of_terminates',"resultAtTerm"),
 (`Computation.Results.len_unique,"resultLengthUnique"),(`Computation.exists_results_of_mem,"fromMembership"),
 (`Computation.think_mem,"forwardDelay"),(`Computation.of_think_mem,"backwardDelay"),
 (`Computation.thinkN_mem,"delayIff"),(`Computation.think_terminates,"terminatesDelay"),
 (`Computation.of_think_terminates,"terminatesUndelay"),(`Computation.thinkN_terminates,"terminatesDelayN"),
 (`Computation.of_thinkN_terminates,"terminatesUndelayN"),(`Computation.think_equiv,"equivDelay"),
 (`Computation.thinkN_equiv,"equivDelayN"),(`Computation.terminates_bind,"terminateBind"),
 (`Computation.liftRel_def,"liftRelProcess"),(`Computation.liftRel_think_left,"liftDelayLeft"),
 (`Computation.liftRel_think_right,"liftDelayRight")]
 for (src,n) in pairs do
  let dst:=Name.str root n
  let some raw:=env.find? src | IO.println ("MISSING "++toString src); continue
  let some clean:=env.find? dst | IO.println ("MISSING "++toString dst); continue
  let lev:=raw.levelParams.map Level.param
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  let defeq:=Kernel.isDefEq env {} raw.type ct |>.toOption
  let mut ds:Array String:=#[]
  for c in raw.type.getUsedConstants do
   for ax in ←collectAxioms c do
    unless ds.contains ax.toString do ds:=ds.push ax.toString
  let ax ← collectAxioms dst
  IO.println (toString src ++ " " ++ toString defeq ++ " " ++ (toJson ds).compress ++ " " ++ (toJson (ax.map toString)).compress)
  if defeq != some true then
   IO.println (toString (←Meta.ppExpr raw.type))
   IO.println (toString (←Meta.ppExpr ct))
