import IntXgcdSupport
import IntXgcdReplay_gcd_remainder_step
import Lean.Util.CollectAxioms
namespace Peanlib.IntXgcdPort
open Peanlib.IntXgcd Peanlib.Compare
theorem xgcdAux_fst (x y:Nat) : ∀ s t u v:Int,(Nat.xgcdAux x s t y u v).1=Nat.gcd x y :=
  xgcdFirstCF IntXgcdReplay_gcd_remainder_step.exportedNegative IntXgcdReplay_gcd_zero_left.exportedNegative x y
end Peanlib.IntXgcdPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Nat.xgcdAux_fst
  let t ← getConstInfo ``Peanlib.IntXgcdPort.xgcdAux_fst
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.xgcdAux_fst"
  let ax ← collectAxioms ``Peanlib.IntXgcdPort.xgcdAux_fst
  unless ax.isEmpty do throwError "Axioms in Nat.xgcdAux_fst: {ax}"
  logInfo "exact zero-axiom: Nat.xgcdAux_fst"
