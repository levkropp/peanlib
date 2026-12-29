import NatModCast
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for src in [`AddCommGroup.ModEq.natCast, `AddCommGroup.natCast_modEq_natCast, `Nat.ModEq.of_natCast] do
    let some (.thmInfo raw) := env.find? src | throwError "not a theorem {src}"
    let mut deps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless deps.contains ax.toString do deps := deps.push ax.toString
    IO.println s!"{src} {((toJson (deps.qsort (· < ·))).compress)}"
