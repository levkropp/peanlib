import Replay
import PellMultipleModSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPower Peanlib.CheckedPellMultipleMod Peanlib.Compare
theorem xy_modEq_yn {a:Nat} (a1:1<a) (n:Nat) (k:Nat) : sameMod (Nat.pow (ynClean a a1 n) 2) (xnClean a a1 (n*k)) (Nat.pow (xnClean a a1 n) k) ∧ sameMod (Nat.pow (ynClean a a1 n) 3) (ynClean a a1 (n*k)) (k*Nat.pow (xnClean a a1 n) (k-1)*ynClean a a1 n) := by
  have C : MultipleCert := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a n no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a n no))
    · intro a d m x y h k u v p j q h0 h1 h2 h3 no
      exact Replay.exportedNegative (fun _ t=>t (fun _ tail=>tail (fun f _=>f a d m x y h k u v p j q h0 h1 h2 h3 no)))
    · intro a d m x y z w h h0 no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun _ f=>f a d m x y z w h h0 no)))
  exact modCF C a a1 n k
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xy_modEq_yn
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xy_modEq_yn
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xy_modEq_yn"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xy_modEq_yn
 unless ax.isEmpty do throwError "Axioms in Pell.xy_modEq_yn: {ax}"
 logInfo "exact zero-axiom: Pell.xy_modEq_yn"
