import Replay
import PellSquareDivSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSquareDiv Peanlib.Compare
theorem dvd_of_ysq_dvd {a:Nat} (a1:1<a) {n t:Nat} (h:ynClean a a1 n*ynClean a a1 n∣ynClean a a1 t) : ynClean a a1 n∣t := by
  have C : SquareDivCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n t x y z w a1 prm p q h no
      exact Replay.exportedNegative (fun _ f=>f a d n t x y z w a1 prm p q h no)
  exact indexDvdCF C a a1 h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.dvd_of_ysq_dvd
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.dvd_of_ysq_dvd
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.dvd_of_ysq_dvd"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.dvd_of_ysq_dvd
 unless ax.isEmpty do throwError "Axioms in Pell.dvd_of_ysq_dvd: {ax}"
 logInfo "exact zero-axiom: Pell.dvd_of_ysq_dvd"
