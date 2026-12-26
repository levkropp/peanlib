import QRNegTwoExact
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let raw ← Elab.Term.elabTerm (← `(∀ (p:Nat) [Fact (Nat.Prime p)], p≠2 → (IsSquare (-2:ZMod p) ↔ p%8=1 ∨ p%8=3))) none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let raw ← instantiateMVars raw
  let env ← getEnv
  let name := `Peanlib.QRNegTwoExact.exists_sq_eq_neg_two_iff
  let some (.thmInfo info) := env.find? name | throwError "proof missing"
  let .ok true := Kernel.isDefEq env {} raw info.type | throwError "raw source-shaped type mismatch"
  let .ok _:=Kernel.check env {} (Expr.letE `checked raw (mkConst name) (.bvar 0) false) | throwError "typed let mismatch"
  IO.println s!"exact source-shaped kernel defeq and typed let: {name}"
