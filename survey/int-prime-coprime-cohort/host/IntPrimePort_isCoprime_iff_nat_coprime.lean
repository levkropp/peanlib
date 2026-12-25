import IntPrimeSupport
import ZModXgcdReplay_458331cfd9516096
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntPrimePort
open Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntParity Peanlib.IntFib Peanlib.Compare
theorem isCoprime_iff_nat_coprime {a b:Int} : icoprimeX a b↔Nat.gcd a.natAbs b.natAbs=1 :=
  coprimeGcdSignedCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative a b
end Peanlib.IntPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.isCoprime_iff_nat_coprime
  let t ← getConstInfo ``Peanlib.IntPrimePort.isCoprime_iff_nat_coprime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.isCoprime_iff_nat_coprime"
  let ax ← collectAxioms ``Peanlib.IntPrimePort.isCoprime_iff_nat_coprime
  unless ax.isEmpty do throwError "Axioms in Int.isCoprime_iff_nat_coprime: {ax}"
  logInfo "exact zero-axiom: Int.isCoprime_iff_nat_coprime"
