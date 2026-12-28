import StreamResidual
open Lean Elab Command
run_cmd liftTermElabM do
 let env←getEnv
 let root:=`Peanlib.StreamResidualDraft
 let pairs : List (Name × String) := [(`Stream'.drop_append_of_le_length,"dropAppendBound"),(`Stream'.drop_append_stream,"dropAppend"),(`Stream'.append_right_injective,"appendTailInjective"),(`Stream'.append_right_inj,"appendTailInj"),(`Stream'.cons_injective_right,"tailInjective"),(`Stream'.cons_injective2,"consInjective"),(`Stream'.cons_injective_left,"headInjective")]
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
