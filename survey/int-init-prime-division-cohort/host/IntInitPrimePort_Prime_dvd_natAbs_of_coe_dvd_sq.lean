import IntInitPrimeSupport
import ZModXgcdReplay_458331cfd9516096
import Mathlib.Data.Int.DivMod
import Lean.Util.CollectAxioms
namespace Peanlib.IntInitPrimePort
open Peanlib.IntInitPrime Peanlib.IntPrime Peanlib.ZModInt
theorem Prime_dvd_natAbs_of_coe_dvd_sq {p:Nat} (hp:znatPrime p) (k:Int) (h:Int.ofNat p∣Int.pow k 2) : p∣k.natAbs :=
  primeDvdPowSignedCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative hp h
end Peanlib.IntInitPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.Prime.dvd_natAbs_of_coe_dvd_sq
  let t ← getConstInfo ``Peanlib.IntInitPrimePort.Prime_dvd_natAbs_of_coe_dvd_sq
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.Prime.dvd_natAbs_of_coe_dvd_sq"
  let ax ← collectAxioms ``Peanlib.IntInitPrimePort.Prime_dvd_natAbs_of_coe_dvd_sq
  unless ax.isEmpty do throwError "Axioms in Int.Prime.dvd_natAbs_of_coe_dvd_sq: {ax}"
  logInfo "exact zero-axiom: Int.Prime.dvd_natAbs_of_coe_dvd_sq"
