import Replay
import PellSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell
theorem x_inv {d:Int} (a:Sol d) : ix a=sx a := by
  have h0 : (sx a)=(sx a) := by
    have E : Eqv (encode (sx a)) (encode (sx a)) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 _ => no (f4 (encode (sx a)).pos (encode (sx a)).neg))))))
    exact (decode_encode (sx a)).symm.trans (((eqv_iff _ _).mp E).trans (decode_encode (sx a)))
  exact h0
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.Solution₁.x_inv
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.x_inv
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.Solution₁.x_inv"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.x_inv
 unless ax.isEmpty do throwError "Axioms in Pell.Solution₁.x_inv: {ax}"
 logInfo "exact zero-axiom: Pell.Solution₁.x_inv"
