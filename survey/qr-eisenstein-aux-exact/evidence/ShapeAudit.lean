import EisensteinExact
import Lean.Util.CollectAxioms
open Lean Elab Command Finset
run_cmd liftTermElabM do
  let raw ← Elab.Term.elabTerm (← `(∀ (p:Nat) [Fact p.Prime] [Fact (p%2=1)] {a:Nat}, a%2=1 →
    ((a:ZMod p)≠0) →
    Nat.ModEq 2 ((Finset.filter (fun x : Nat=>p/2 < ((a:ZMod p)*(x:ZMod p)).val) (Finset.Ico 1 (p/2).succ)).card)
      ((Finset.Ico 1 (p/2).succ).sum (fun x : Nat=>x*a/p)))) none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let raw ← instantiateMVars raw
  let env ← getEnv
  let name := `Peanlib.EisensteinExact.eisenstein_lemma_aux
  let some (.thmInfo proof) := env.find? name | throwError "proof missing"
  let .ok true := Kernel.isDefEq env {} raw proof.type | throwError "original source-shaped type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw (mkConst name) (.bvar 0) false) | throwError "typed let failed"
  IO.println "Exact raw source-shaped type and typed-let accepted."
