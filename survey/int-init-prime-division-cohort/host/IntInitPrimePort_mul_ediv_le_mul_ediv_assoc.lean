import IntInitPrimeSupport
import ExtReplay_8023228f2c6e6f69
import Mathlib.Data.Int.DivMod
import Lean.Util.CollectAxioms
namespace Peanlib.IntInitPrimePort
open Peanlib.IntInitPrime Peanlib.IntPrime Peanlib.ZModInt
theorem mul_ediv_le_mul_ediv_assoc {a:Int} (ha:0≤a) (b:Int) {c:Int} (hc:0≤c) : a*(b/c)≤(a*b)/c :=
  mulEdivLeSignedCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative ha b hc
end Peanlib.IntInitPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mul_ediv_le_mul_ediv_assoc
  let t ← getConstInfo ``Peanlib.IntInitPrimePort.mul_ediv_le_mul_ediv_assoc
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.mul_ediv_le_mul_ediv_assoc"
  let ax ← collectAxioms ``Peanlib.IntInitPrimePort.mul_ediv_le_mul_ediv_assoc
  unless ax.isEmpty do throwError "Axioms in Int.mul_ediv_le_mul_ediv_assoc: {ax}"
  logInfo "exact zero-axiom: Int.mul_ediv_le_mul_ediv_assoc"
