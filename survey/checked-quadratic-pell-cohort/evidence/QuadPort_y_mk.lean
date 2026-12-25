import Replay
import PellSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell
theorem y_mk {d:Int} (x y:Int) (prop : Int.pow x 2-d*Int.pow y 2=1) : (⟨x,y⟩:Zsqrtd d).im=y := by
  have h0 : (y)=(y) := by
    have E : Eqv (encode (y)) (encode (y)) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun f9 _ => no (f9 (encode (y)).pos (encode (y)).neg)))))))))))
    exact (decode_encode (y)).symm.trans (((eqv_iff _ _).mp E).trans (decode_encode (y)))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.Solution₁.y_mk
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.y_mk
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.Solution₁.y_mk"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.y_mk
 unless ax.isEmpty do throwError "Axioms in Pell.Solution₁.y_mk: {ax}"
 logInfo "exact zero-axiom: Pell.Solution₁.y_mk"
