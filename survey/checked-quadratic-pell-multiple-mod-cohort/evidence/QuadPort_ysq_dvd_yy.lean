import Replay
import PellMultipleModSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPower Peanlib.CheckedPellMultipleMod Peanlib.Compare
theorem ysq_dvd_yy {a:Nat} (a1:1<a) (n:Nat) : ynClean a a1 n*ynClean a a1 n ∣ ynClean a a1 (n*ynClean a a1 n) := by
  have C : MultipleCert := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a n no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a n no))
    · intro a d m x y h k u v p j q h0 h1 h2 h3 no
      exact Replay.exportedNegative (fun _ t=>t (fun _ tail=>tail (fun f _=>f a d m x y h k u v p j q h0 h1 h2 h3 no)))
    · intro a d m x y z w h h0 no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun _ f=>f a d m x y z w h h0 no)))
  exact squareDvdCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.ysq_dvd_yy
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.ysq_dvd_yy
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.ysq_dvd_yy"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.ysq_dvd_yy
 unless ax.isEmpty do throwError "Axioms in Pell.ysq_dvd_yy: {ax}"
 logInfo "exact zero-axiom: Pell.ysq_dvd_yy"
