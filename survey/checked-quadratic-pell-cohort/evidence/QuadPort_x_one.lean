import Replay
import PellSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell
theorem x_one {d:Int} : (qone d).re=1 := by
  have h0 : (1:Int)=(1:Int) := by
    have E : Eqv (natCode 1) (natCode 1) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun f0 _ => no (f0))
    exact (natCode_correct 1).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 1))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.Solution₁.x_one
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.x_one
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.Solution₁.x_one"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.x_one
 unless ax.isEmpty do throwError "Axioms in Pell.Solution₁.x_one: {ax}"
 logInfo "exact zero-axiom: Pell.Solution₁.x_one"
