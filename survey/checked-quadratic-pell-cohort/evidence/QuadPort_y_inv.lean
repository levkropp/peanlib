import Replay
import PellSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell
theorem y_inv {d:Int} (a:Sol d) : iy a=-sy a := by
  have h0 : (-(sy a))=(-(sy a)) := by
    have E : Eqv (rawNeg (encode (sy a))) (rawNeg (encode (sy a))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun f5 _ => no (f5 (encode (sy a)).pos (encode (sy a)).neg)))))))
    exact (neg_correct _ (decode_encode (sy a))).symm.trans (((eqv_iff _ _).mp E).trans (neg_correct _ (decode_encode (sy a))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.Solution₁.y_inv
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.y_inv
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.Solution₁.y_inv"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.y_inv
 unless ax.isEmpty do throwError "Axioms in Pell.Solution₁.y_inv: {ax}"
 logInfo "exact zero-axiom: Pell.Solution₁.y_inv"
