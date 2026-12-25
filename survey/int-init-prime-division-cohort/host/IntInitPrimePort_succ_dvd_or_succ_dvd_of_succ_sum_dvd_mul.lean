import IntInitPrimeSupport
import ZModXgcdReplay_458331cfd9516096
import Mathlib.Data.Int.DivMod
import Lean.Util.CollectAxioms
namespace Peanlib.IntInitPrimePort
open Peanlib.IntInitPrime Peanlib.IntPrime Peanlib.ZModInt
theorem succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul {p:Nat} (p_prime:znatPrime p) {m n:Int} {k l:Nat} (hpm:Int.ofNat (Nat.pow p k)∣m) (hpn:Int.ofNat (Nat.pow p l)∣n) (hpmn:Int.ofNat (Nat.pow p (k+l+1))∣m*n) : Int.ofNat (Nat.pow p (k+1))∣m∨Int.ofNat (Nat.pow p (l+1))∣n :=
  succDvdSplitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative p_prime hpm hpn hpmn
end Peanlib.IntInitPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
  let t ← getConstInfo ``Peanlib.IntInitPrimePort.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul"
  let ax ← collectAxioms ``Peanlib.IntInitPrimePort.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
  unless ax.isEmpty do throwError "Axioms in Int.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul: {ax}"
  logInfo "exact zero-axiom: Int.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul"
