import IntPrimeSupport
import IntPrimeReplay_nat_coprime_two_right
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntPrimePort
open Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntParity Peanlib.IntFib Peanlib.Compare
theorem isCoprime_two_right {m:Int} : icoprimeX m 2↔iOdd m :=
  (coprimeGcdSignedCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative _ _).trans (((nBiIff (nCoprimeIff m.natAbs 2) (negOddRemainderCF m.natAbs)).mp (IntPrimeReplay_nat_coprime_two_right.exportedNegative m.natAbs)).trans ((natOddModCF m.natAbs).symm.trans (oddAbsCF Replay_parity_auto_b08834f2b77d044a.exportedNegative m)))
end Peanlib.IntPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.isCoprime_two_right
  let t ← getConstInfo ``Peanlib.IntPrimePort.isCoprime_two_right
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.isCoprime_two_right"
  let ax ← collectAxioms ``Peanlib.IntPrimePort.isCoprime_two_right
  unless ax.isEmpty do throwError "Axioms in Int.isCoprime_two_right: {ax}"
  logInfo "exact zero-axiom: Int.isCoprime_two_right"
