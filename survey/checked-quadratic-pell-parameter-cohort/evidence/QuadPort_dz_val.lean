import Replay
import PellParameterSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellParameter Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem dz_val {a:Nat} (a1:1<a) : Int.ofNat (a*a-1)=Int.ofNat a*Int.ofNat a-1 := by
  have C : ParamCert := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a d h s
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun f _=>no (f a d h s))
    · intro a d h s no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a d h s no))
    · intro A B h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun f _=>no (f A B h))))
    · intro A B h no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun _ f=>f A B h no)))
  exact dzCF C a a1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.dz_val
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.dz_val
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.dz_val"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.dz_val
 unless ax.isEmpty do throwError "Axioms in Pell.dz_val: {ax}"
 logInfo "exact zero-axiom: Pell.dz_val"
