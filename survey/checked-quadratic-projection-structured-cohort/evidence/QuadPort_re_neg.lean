import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem re_neg {d:Int} (z:Zsqrtd d) : (qneg z).re=-z.re := by
  have h0 : (-(z.re))=(-(z.re)) := by
    have E : Eqv (rawNeg (encode (z.re))) (rawNeg (encode (z.re))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun f18 _ => no (f18 (encode (z.re)).pos (encode (z.re)).neg))))))))))))))))))))
    exact (neg_correct _ (decode_encode (z.re))).symm.trans (((eqv_iff _ _).mp E).trans (neg_correct _ (decode_encode (z.re))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.re_neg
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.re_neg
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.re_neg"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.re_neg
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.re_neg: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.re_neg"
