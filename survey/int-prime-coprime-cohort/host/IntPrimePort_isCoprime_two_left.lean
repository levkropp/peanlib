import IntPrimeSupport
import IntPrimeReplay_nat_coprime_two_left
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntPrimePort
open Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntParity Peanlib.IntFib Peanlib.Compare
theorem isCoprime_two_left {m:Int} : icoprimeX 2 m↔iOdd m :=
  (coprimeGcdSignedCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative _ _).trans (((nBiIff (nCoprimeIff 2 m.natAbs) (negOddRemainderCF m.natAbs)).mp (IntPrimeReplay_nat_coprime_two_left.exportedNegative m.natAbs)).trans ((natOddModCF m.natAbs).symm.trans (oddAbsCF Replay_parity_auto_b08834f2b77d044a.exportedNegative m)))
end Peanlib.IntPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.isCoprime_two_left
  let t ← getConstInfo ``Peanlib.IntPrimePort.isCoprime_two_left
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.isCoprime_two_left"
  let ax ← collectAxioms ``Peanlib.IntPrimePort.isCoprime_two_left
  unless ax.isEmpty do throwError "Axioms in Int.isCoprime_two_left: {ax}"
  logInfo "exact zero-axiom: Int.isCoprime_two_left"
