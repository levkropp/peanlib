import GaussAuxExact
import Lean.Util.CollectAxioms
open Lean Elab Command Finset
run_cmd liftTermElabM do
  let raw ← Elab.Term.elabTerm (← `(∀ (p:Nat) [Fact p.Prime] {a:Int}, (a:ZMod p)≠0 →
    (a ^ (p/2) : ZMod p) = ((-1) ^ (Finset.filter (fun x : Nat=>p/2 < (a * (x:ZMod p) : ZMod p).val) (Finset.Ico 1 (p/2).succ)).card : ZMod p))) none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let raw ← instantiateMVars raw
  let env ← getEnv
  let name := `Peanlib.GaussAuxExact.gauss_lemma_aux
  let some (.thmInfo proof) := env.find? name | throwError "missing saved proof"
  let .ok true:=Kernel.isDefEq env {} raw proof.type | throwError "source-shaped type mismatch"
  let .ok _:=Kernel.check env {} (Expr.letE `checked raw (mkConst name) (.bvar 0) false) | throwError "typed let failed"
  IO.println "Exact original source-shaped type and typed let accepted."
