import Replay
import NormNonposSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedQuadNorm
theorem norm_nonneg {d:Int} (hd:d≤0) (n:Zsqrtd d) : (0:Int)≤qnorm n := by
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
  have hp : 0≤magNorm d.natAbs n.re.natAbs n.im.natAbs := (negLeIff _ _).mp (fun no => Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 _ => f4 d.natAbs n.re.natAbs n.im.natAbs no))))))
  change (0:Int)≤n.re*n.re-d*n.im*n.im
  rw [V]
  exact natLeIntZero hp
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.norm_nonneg
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.norm_nonneg
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.norm_nonneg"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.norm_nonneg
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.norm_nonneg: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.norm_nonneg"
