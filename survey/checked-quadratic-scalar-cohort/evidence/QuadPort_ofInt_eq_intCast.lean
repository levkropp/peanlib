import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem ofInt_eq_intCast {d:Int} (n:Int) : qint d n=qint d n := by
  have h0 : (n)=(n) := by
    have E : Eqv (encode (n)) (encode (n)) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun f16 _ => no (f16 (encode (n)).pos (encode (n)).neg))))))))))))))))))
    exact (decode_encode (n)).symm.trans (((eqv_iff _ _).mp E).trans (decode_encode (n)))
  have h1 : (0:Int)=(0:Int) := by
    have E : Eqv (natCode 0) (natCode 0) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun f17 _ => no (f17)))))))))))))))))))
    exact (natCode_correct 0).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
  change (⟨(n),(0:Int)⟩:Zsqrtd d)=⟨(n),(0:Int)⟩
  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.ofInt_eq_intCast
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.ofInt_eq_intCast
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.ofInt_eq_intCast"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.ofInt_eq_intCast
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.ofInt_eq_intCast: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.ofInt_eq_intCast"
