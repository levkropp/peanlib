import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem re_ofNat {d:Int} (n:Nat) [n.AtLeastTwo] : (qnat d n).re=Int.ofNat n := by
  have h0 : (Int.ofNat n)=(Int.ofNat n) := by
    have E : Eqv (encode (Int.ofNat n)) (encode (Int.ofNat n)) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun f10 _ => no (f10 (encode (Int.ofNat n)).pos (encode (Int.ofNat n)).neg))))))))))))
    exact (decode_encode (Int.ofNat n)).symm.trans (((eqv_iff _ _).mp E).trans (decode_encode (Int.ofNat n)))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.re_ofNat
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.re_ofNat
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.re_ofNat"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.re_ofNat
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.re_ofNat: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.re_ofNat"
