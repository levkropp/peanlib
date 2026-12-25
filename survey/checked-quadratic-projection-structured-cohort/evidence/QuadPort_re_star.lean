import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem re_star {d:Int} (z:Zsqrtd d) : (qstar z).re=z.re := by
  have h0 : (z.re)=(z.re) := by
    have E : Eqv (encode (z.re)) (encode (z.re)) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun f19 _ => no (f19 (encode (z.re)).pos (encode (z.re)).neg)))))))))))))))))))))
    exact (decode_encode (z.re)).symm.trans (((eqv_iff _ _).mp E).trans (decode_encode (z.re)))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.re_star
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.re_star
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.re_star"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.re_star
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.re_star: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.re_star"
