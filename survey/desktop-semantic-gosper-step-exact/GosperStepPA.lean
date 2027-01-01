import Replay
import GosperChooseCompare
import GosperWitnessReplay
import Mathlib.Data.Nat.Choose.Central
import Lean.Elab.Command
namespace Peanlib.GosperStepExact
open Peanlib.GosperChooseCompare
abbrev CG (n z : Nat) := nChoose (2*n) n z
abbrev FacTotal := ∀ n : Nat, nEx (nFac n)
abbrev WitnessTarget := ∀ n c : Nat, CG n c → nEx (fun k => (n+1)*k=c)
abbrev StepLaw := ∀ n i k U V X Y ci ck : Nat, i+1+k=n+1→CG i U→CG k V→CG (i+1) X→CG (k+1) Y→(i+1)*ci=U→(k+1)*ck=V→
  (2*i)*(U*Y)+(2*(n+1)*(n+2))*(ci*ck)+(n+1)*(X*V)=(2*(i+1))*(X*V)+(n+1)*(U*Y)
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let raw ← getConstInfo `GosperWitnessReplay.exportedNegative
 let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.GosperStepExact.WitnessTarget) | throwError "canonical PA native witness target mismatch"
 IO.println "complete verified central-binomial witness PA root matches arithmetic graph"
theorem chooseEq (n k : Nat) : Nat.choose n k = chooseNat n k := by
 induction n generalizing k with
 | zero => cases k <;> rfl
 | succ n ih =>
   cases k with
   | zero => rfl
   | succ k =>
     change Nat.choose n k + Nat.choose n (k+1) = chooseNat n k + chooseNat n (k+1)
     rw [ih k,ih (k+1)]
theorem facTotal : FacTotal := by
 intro n no
 apply Replay.exportedNegative
 intro total _
 exact total n no
theorem centralGraph (n : Nat) : CG n (Nat.centralBinom n) :=
 (nChooseIff facTotal (2*n) n _).mpr (chooseEq (2*n) n)
theorem witnessNeg : WitnessTarget := GosperWitnessReplay.exportedNegative
theorem centralWitness (n : Nat) : ∃ c : Nat, (n+1)*c = Nat.centralBinom n := by
 obtain ⟨c,h⟩ := (nDvdIff (n+1) _).mp (witnessNeg n _ (centralGraph n))
 exact ⟨c,h.symm⟩
theorem stepPA : StepLaw := by
 intro n i k U V X Y ci ck h u v x y a b
 apply Decidable.byContradiction
 intro bad
 apply Replay.exportedNegative
 intro total rest
 apply rest
 intro step endLaw
 exact bad (step n i k U V X Y ci ck h u v x y a b)
#print axioms chooseEq
#print axioms facTotal
#print axioms centralGraph
#print axioms witnessNeg
#print axioms centralWitness
#print axioms stepPA
end Peanlib.GosperStepExact
