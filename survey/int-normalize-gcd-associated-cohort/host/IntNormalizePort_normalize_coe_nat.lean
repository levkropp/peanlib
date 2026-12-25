import IntNormalizeSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem normalize_coe_nat (n:Nat) : normalizeI (Int.ofNat n)=Int.ofNat n :=
  normNatCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative n
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.normalize_coe_nat
  let t ← getConstInfo ``Peanlib.IntNormalizePort.normalize_coe_nat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.normalize_coe_nat"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.normalize_coe_nat
  unless ax.isEmpty do throwError "Axioms in Int.normalize_coe_nat: {ax}"
  logInfo "exact zero-axiom: Int.normalize_coe_nat"
