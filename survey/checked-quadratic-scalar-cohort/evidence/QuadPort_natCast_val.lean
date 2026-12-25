import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem natCast_val {d:Int} (n:Nat) : qnat d n=⟨Int.ofNat n,0⟩ := by
  have h0 : (Int.ofNat n)=(Int.ofNat n) := by
    have E : Eqv (encode (Int.ofNat n)) (encode (Int.ofNat n)) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun f18 t18 => no (f18 (encode (Int.ofNat n)).pos (encode (Int.ofNat n)).neg))))))))))))))))))))
    exact (decode_encode (Int.ofNat n)).symm.trans (((eqv_iff _ _).mp E).trans (decode_encode (Int.ofNat n)))
  have h1 : (0:Int)=(0:Int) := by
    have E : Eqv (natCode 0) (natCode 0) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun f18 t18 => no (t18))))))))))))))))))))
    exact (natCode_correct 0).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
  change (⟨(Int.ofNat n),(0:Int)⟩:Zsqrtd d)=⟨(Int.ofNat n),(0:Int)⟩
  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.natCast_val
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.natCast_val
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.natCast_val"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.natCast_val
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.natCast_val: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.natCast_val"
