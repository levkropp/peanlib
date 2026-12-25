import Replay
import NormNonposSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedQuadNorm
theorem norm_eq_zero_iff {d:Int} (hd:d<0) (z:Zsqrtd d) : qnorm z=0 ↔ z=qzero d := by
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
  have V := normValueCF H d (strictNegNonpos hd) z.re z.im
  constructor
  · intro h
    have hn : magNorm d.natAbs z.re.natAbs z.im.natAbs=0 := Int.ofNat.inj (V.symm.trans h)
    have hp : 1≤d.natAbs := magPositive hd
    have hre : z.re.natAbs=0 := by
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun f5 _ => no (f5 d.natAbs z.re.natAbs z.im.natAbs ((negLeIff _ _).mpr hp) hn)))))))
    have him : z.im.natAbs=0 := by
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun f6 t6 => no (f6 d.natAbs z.re.natAbs z.im.natAbs ((negLeIff _ _).mpr hp) hn))))))))
    cases z with
    | mk a b => exact congrArg₂ (fun x y:Int=>(⟨x,y⟩:Zsqrtd d)) (magZero hre) (magZero him)
  · intro hz
    cases hz
    have e : magNorm d.natAbs 0 0=0 := by
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun f6 t6 => no (t6 d.natAbs 0 0 rfl rfl))))))))
    exact V.trans (congrArg Int.ofNat e)
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.norm_eq_zero_iff
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.norm_eq_zero_iff
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.norm_eq_zero_iff"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.norm_eq_zero_iff
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.norm_eq_zero_iff: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.norm_eq_zero_iff"
