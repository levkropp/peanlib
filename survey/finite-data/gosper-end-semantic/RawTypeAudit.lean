import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? (Name.str (Name.num `_private.Mathlib.Combinatorics.Enumerative.Catalan.Basic 0) "gosper_catalan_sub_eq_central_binom_div") | throwError "raw original source missing"
  let pp ← Meta.ppExpr (← Meta.inferType (mkConst (Name.str (Name.num `_private.Mathlib.Combinatorics.Enumerative.Catalan.Basic 0) "gosper_catalan_sub_eq_central_binom_div")))
  IO.println s!"{(Name.str (Name.num `_private.Mathlib.Combinatorics.Enumerative.Catalan.Basic 0) "gosper_catalan_sub_eq_central_binom_div")} : {pp}"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println (toJson rawDeps).compress
