import IntInitPrimeSupport
import ExtReplay_8023228f2c6e6f69
import Mathlib.Data.Int.DivMod
import Lean.Util.CollectAxioms
namespace Peanlib.IntInitPrimePort
open Peanlib.IntInitPrime Peanlib.IntPrime Peanlib.ZModInt
theorem exists_lt_and_lt_iff_not_dvd {n:Int} (m:Int) (hn:0<n) : (∃ k:Int,n*k<m∧m<n*(k+1))↔¬n∣m :=
  betweenNonDvdCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative m hn
end Peanlib.IntInitPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.exists_lt_and_lt_iff_not_dvd
  let t ← getConstInfo ``Peanlib.IntInitPrimePort.exists_lt_and_lt_iff_not_dvd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.exists_lt_and_lt_iff_not_dvd"
  let ax ← collectAxioms ``Peanlib.IntInitPrimePort.exists_lt_and_lt_iff_not_dvd
  unless ax.isEmpty do throwError "Axioms in Int.exists_lt_and_lt_iff_not_dvd: {ax}"
  logInfo "exact zero-axiom: Int.exists_lt_and_lt_iff_not_dvd"
