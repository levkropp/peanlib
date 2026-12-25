import Replay
import NormNonposSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedQuadNorm
theorem abs_norm {d:Int} (hd:d≤0) (n:Zsqrtd d) : absClean (qnorm n)=qnorm n := by
  have H : NormCert := by
    intro k a b
    refine ⟨?_,?_,?_,?_⟩
    · unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun f0 _ => no (f0 k a b))
    · unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => no (f1 k a b)))
    · unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => no (f2 k a b))))
    · unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => no (f3 k a b)))))
  have V := normValueCF H d hd n.re n.im
  change absClean (n.re*n.re-d*n.im*n.im)=n.re*n.re-d*n.im*n.im
  rw [V]
  exact absNat _
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.abs_norm
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.abs_norm
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.abs_norm"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.abs_norm
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.abs_norm: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.abs_norm"
