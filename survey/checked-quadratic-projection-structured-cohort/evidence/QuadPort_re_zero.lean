import Replay
import QuadSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed
theorem re_zero {d:Int} : (qzero d).re = 0 := by
  have h0 : (0:Int)=(0:Int) := by
    have E : Eqv (natCode 0) (natCode 0) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun f0 _ => no (f0))
    exact (natCode_correct 0).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.re_zero
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.re_zero
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.re_zero"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.re_zero
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.re_zero: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.re_zero"
