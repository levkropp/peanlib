import Mathlib.Data.Multiset.ZeroCons
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Multiset.card_cons
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw):=env.find? `Multiset.card_cons | throwError "source missing"
  let mut ds:Array String:=#[]
  for d in raw.type.getUsedConstants do
    for ax in ← collectAxioms d do
      unless ds.contains ax.toString do ds:=ds.push ax.toString
  IO.println (toJson ds).compress