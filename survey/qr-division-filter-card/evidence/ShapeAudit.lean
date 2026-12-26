import DivCardExact
import Lean.Util.CollectAxioms
open Lean Elab Command Finset
run_cmd liftTermElabM do
  let raw ← Elab.Term.elabTerm (← `(∀ {a b c : Nat}, 0<b → a/b≤c →
      a/b = (Finset.filter (fun x=>x*b≤a) (Finset.Ico 1 c.succ)).card)) none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let raw ← instantiateMVars raw
  let env ← getEnv
  let theoremName := `Peanlib.DivCardExact.div_eq_filter_card
  let some (.thmInfo proof) := env.find? theoremName | throwError "missing proof"
  let .ok true:=Kernel.isDefEq env {} raw proof.type | throwError "original source-shaped type mismatch"
  let .ok _:=Kernel.check env {} (Expr.letE `checked raw (mkConst theoremName) (.bvar 0) false) | throwError "typed let rejected"
  IO.println "Exact original source-shaped type and typed-let passed."
