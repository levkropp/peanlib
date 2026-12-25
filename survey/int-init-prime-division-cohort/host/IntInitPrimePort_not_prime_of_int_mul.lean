import IntInitPrimeSupport
import ZModXgcdReplay_458331cfd9516096
import Mathlib.Data.Int.DivMod
import Lean.Util.CollectAxioms
namespace Peanlib.IntInitPrimePort
open Peanlib.IntInitPrime Peanlib.IntPrime Peanlib.ZModInt
theorem not_prime_of_int_mul {a b:Int} {c:Nat} (ha:a.natAbs≠1) (hb:b.natAbs≠1) (hc:a*b=Int.ofNat c) : ¬znatPrime c :=
  notPrimeMulCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative ha hb hc
end Peanlib.IntInitPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.not_prime_of_int_mul
  let t ← getConstInfo ``Peanlib.IntInitPrimePort.not_prime_of_int_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.not_prime_of_int_mul"
  let ax ← collectAxioms ``Peanlib.IntInitPrimePort.not_prime_of_int_mul
  unless ax.isEmpty do throwError "Axioms in Int.not_prime_of_int_mul: {ax}"
  logInfo "exact zero-axiom: Int.not_prime_of_int_mul"
