import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem star_mk {d:Int} (x y:Int) : qstar (⟨x,y⟩:Zsqrtd d)=⟨x,-y⟩ := by
  have h0 : (x)=(x) := by
    have E : Eqv (encode (x)) (encode (x)) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun _ t23 => t23 (fun f24 _ => no (f24 (encode (x)).pos (encode (x)).neg))))))))))))))))))))))))))
    exact (decode_encode (x)).symm.trans (((eqv_iff _ _).mp E).trans (decode_encode (x)))
  have h1 : (-(y))=(-(y)) := by
    have E : Eqv (rawNeg (encode (y))) (rawNeg (encode (y))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun _ t23 => t23 (fun _ t24 => t24 (fun f25 t25 => no (f25 (encode (y)).pos (encode (y)).neg)))))))))))))))))))))))))))
    exact (neg_correct _ (decode_encode (y))).symm.trans (((eqv_iff _ _).mp E).trans (neg_correct _ (decode_encode (y))))
  change (⟨(x),(-(y))⟩:Zsqrtd d)=⟨(x),(-(y))⟩
  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.star_mk
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.star_mk
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.star_mk"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.star_mk
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.star_mk: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.star_mk"
