import Replay
import PellParameterSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellParameter Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem isPell_nat {a:Nat} (a1:1<a) {x y:Nat} : isPellClean (⟨Int.ofNat x,Int.ofNat y⟩:Zsqrtd (Int.ofNat (a*a-1))) ↔ x*x-(a*a-1)*y*y=1 := by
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
  exact isPellNatCF C a a1 x y
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.isPell_nat
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.isPell_nat
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.isPell_nat"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.isPell_nat
 unless ax.isEmpty do throwError "Axioms in Pell.isPell_nat: {ax}"
 logInfo "exact zero-axiom: Pell.isPell_nat"
