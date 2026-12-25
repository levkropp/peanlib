import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem re_sub {d:Int} (z w:Zsqrtd d) : (qsub z w).re=z.re-w.re := by
  have h0 : ((z.re)-(w.re))=((z.re)-(w.re)) := by
    have E : Eqv (rawAdd (encode (z.re)) (rawNeg (encode (w.re)))) (rawAdd (encode (z.re)) (rawNeg (encode (w.re)))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun f16 _ => no (f16 (encode (z.re)).pos (encode (z.re)).neg (encode (w.re)).pos (encode (w.re)).neg))))))))))))))))))
    exact (add_correct _ _ (decode_encode (z.re)) (neg_correct _ (decode_encode (w.re)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (decode_encode (z.re)) (neg_correct _ (decode_encode (w.re)))))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.re_sub
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.re_sub
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.re_sub"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.re_sub
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.re_sub: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.re_sub"
