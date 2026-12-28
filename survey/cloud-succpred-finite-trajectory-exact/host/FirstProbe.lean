import ArchDraft
open Lean Elab Command
run_cmd liftTermElabM do
 let env←getEnv
 let pairs := [(`exists_succ_iterate_iff_le,`Peanlib.SuccPredArchDraft.existsSuccIff),(`exists_pred_iterate_iff_le,`Peanlib.SuccPredArchDraft.existsPredIff),(`Succ.rec,`Peanlib.SuccPredArchDraft.recSucc),(`Succ.rec_iff,`Peanlib.SuccPredArchDraft.recIffSucc),(`le_total_of_codirected,`Peanlib.SuccPredArchDraft.commonLower),(`Succ.rec_linear,`Peanlib.SuccPredArchDraft.recLinear),(`Succ.rec_bot,`Peanlib.SuccPredArchDraft.recBot)]
 for (src,dst) in pairs do
  let some (.thmInfo raw):=env.find? src | throwError "source missing"
  let some (.thmInfo clean):=env.find? dst | throwError "proof missing"
  let lev:=raw.levelParams.map Level.param
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  IO.println (toString src ++ " " ++ toString (Kernel.isDefEq env {} raw.type ct |>.toOption))
  let mut ds:Array String:=#[]
  for c in raw.type.getUsedConstants do
   for ax in ←collectAxioms c do
    unless ds.contains ax.toString do ds:=ds.push ax.toString
  IO.println (toJson ds).compress
  IO.println (toString (←Meta.ppExpr raw.type))
  IO.println (toString (←Meta.ppExpr ct))
