import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem im_star {d:Int} (z:Zsqrtd d) : (qstar z).im=-z.im := by
  have h0 : (-(z.im))=(-(z.im)) := by
    have E : Eqv (rawNeg (encode (z.im))) (rawNeg (encode (z.im))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun f21 _ => no (f21 (encode (z.im)).pos (encode (z.im)).neg)))))))))))))))))))))))
    exact (neg_correct _ (decode_encode (z.im))).symm.trans (((eqv_iff _ _).mp E).trans (neg_correct _ (decode_encode (z.im))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.im_star
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.im_star
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.im_star"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.im_star
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.im_star: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.im_star"
