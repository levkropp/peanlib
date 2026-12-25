import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem even_sign_iff {z:Int} : Even z.sign↔z=0 :=
  evenSignCF Replay_parity_auto_b08834f2b77d044a.exportedNegative z
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.even_sign_iff
  let t ← getConstInfo ``Peanlib.IntParityPort.even_sign_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.even_sign_iff"
  let ax ← collectAxioms ``Peanlib.IntParityPort.even_sign_iff
  unless ax.isEmpty do throwError "Axioms in Int.even_sign_iff: {ax}"
  logInfo "exact zero-axiom: Int.even_sign_iff"
