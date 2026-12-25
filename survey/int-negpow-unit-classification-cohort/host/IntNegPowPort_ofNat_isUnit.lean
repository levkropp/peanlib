import IntNegPowSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem ofNat_isUnit {n:Nat} : iUnit (Int.ofNat n)↔znatUnit n :=
  unitOfNatCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative n
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ofNat_isUnit
  let t ← getConstInfo ``Peanlib.IntNegPowPort.ofNat_isUnit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ofNat_isUnit"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.ofNat_isUnit
  unless ax.isEmpty do throwError "Axioms in Int.ofNat_isUnit: {ax}"
  logInfo "exact zero-axiom: Int.ofNat_isUnit"
