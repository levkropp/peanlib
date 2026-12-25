import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem two_dvd_mul_add_one (k:Int) : (2:Int)∣k*(k+1) :=
  evenMulSuccDvdCF Replay_parity_auto_b08834f2b77d044a.exportedNegative k
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.two_dvd_mul_add_one
  let t ← getConstInfo ``Peanlib.IntParityPort.two_dvd_mul_add_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.two_dvd_mul_add_one"
  let ax ← collectAxioms ``Peanlib.IntParityPort.two_dvd_mul_add_one
  unless ax.isEmpty do throwError "Axioms in Int.two_dvd_mul_add_one: {ax}"
  logInfo "exact zero-axiom: Int.two_dvd_mul_add_one"
