import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem re_intCast {d:Int} (n:Int) : (qint d n).re=n := by
  have h0 : (n)=(n) := by
    have E : Eqv (encode (n)) (encode (n)) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun f8 _ => no (f8 (encode (n)).pos (encode (n)).neg))))))))))
    exact (decode_encode (n)).symm.trans (((eqv_iff _ _).mp E).trans (decode_encode (n)))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.re_intCast
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.re_intCast
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.re_intCast"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.re_intCast
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.re_intCast: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.re_intCast"
