import Replay
import PellInjectiveSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellInjective Peanlib.Compare
theorem eq_of_xn_modEq {a:Nat} (a1:1<a) {i j n:Nat} (i2n:i≤2*n) (j2n:j≤2*n) (h:sameMod (xnClean a a1 n) (xnClean a a1 i) (xnClean a a1 j)) (ntriv:a=2→n=1→(i=0→j≠2)∧(i=2→j≠0)) : i=j := by
  have C : InjCert := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n i j xi yi xj yj xn yn a1 prm ij j2n h hno hi hj hn
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>no (f a d n i j xi yi xj yj xn yn a1 prm ij j2n h hno hi hj hn)))
    · intro a d n i j xi yi xj yj xn yn a1 prm i2n j2n h guard hi hj hn
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun f _=>no (f a d n i j xi yi xj yj xn yn a1 prm i2n j2n h guard hi hj hn))))
    · intro a d n i j xi yi xj yj xn yn a1 prm ipos hin j4n h hi hj hn ne
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun _ f=>no (f a d n i j xi yi xj yj xn yn a1 prm ipos hin j4n h hi hj hn ne))))
  exact injCF C a a1 i2n j2n h ntriv
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.eq_of_xn_modEq
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.eq_of_xn_modEq
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.eq_of_xn_modEq"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.eq_of_xn_modEq
 unless ax.isEmpty do throwError "Axioms in Pell.eq_of_xn_modEq: {ax}"
 logInfo "exact zero-axiom: Pell.eq_of_xn_modEq"
