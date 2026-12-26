import QRSquareExact
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
run_cmd liftTermElabM do
  let env ← getEnv
  let rawOne ← Elab.Term.elabType (← `(∀ (p q:Nat) [Fact p.Prime] [Fact q.Prime], p%4=1→q≠2→(IsSquare (q:ZMod p) ↔ IsSquare (p:ZMod q))))
  let rawThree ← Elab.Term.elabType (← `(∀ (p q:Nat) [Fact p.Prime] [Fact q.Prime], p%4=3→q%4=3→p≠q→(IsSquare (q:ZMod p) ↔ ¬ IsSquare (p:ZMod q))))
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  for (r,name) in [(rawOne,`Peanlib.QRSquareExact.exists_sq_eq_prime_iff_of_mod_four_eq_one),(rawThree,`Peanlib.QRSquareExact.exists_sq_eq_prime_iff_of_mod_four_eq_three)] do
    let raw ← instantiateMVars r
    let some info := env.find? name | throwError "missing native theorem"
    let .ok true := Kernel.isDefEq env {} raw info.type | throwError "source-shaped type mismatch {name}"
    let .ok _ := Kernel.check env {} (Expr.letE `checked raw (mkConst name) (.bvar 0) false) | throwError "shape assignment rejected"
    IO.println s!"full shaped original type exact: {name}"
