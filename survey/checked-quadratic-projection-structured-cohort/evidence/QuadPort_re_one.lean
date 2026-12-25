import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem re_one {d:Int} : (qone d).re = 1 := by
  have h0 : (1:Int)=(1:Int) := by
    have E : Eqv (natCode 1) (natCode 1) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => no (f2))))
    exact (natCode_correct 1).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 1))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.re_one
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.re_one
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.re_one"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.re_one
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.re_one: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.re_one"
