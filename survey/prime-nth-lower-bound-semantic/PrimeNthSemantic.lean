import Replay
import PrimeNthNative
import Lean.Elab.Command
namespace Peanlib.PrimeNthSemantic
open Peanlib.Compare Peanlib.PrimeNthNative Peanlib.ValuationView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.PrimeNthNative.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "prime nth PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PrimeNthSemantic.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

abbrev RawBelowEq := ∀ n : Nat, Nat.primeCounting' n = Peanlib.PrimeCountingView.countBelow n
theorem cleanCountRefl : ∀ n : Nat, Peanlib.PrimeCountingView.countBelow n=Peanlib.PrimeCountingView.countBelow n :=
  fun _=>rfl
abbrev RawPrimeEquiv := ∀ n:Nat, Nat.Prime n↔Peanlib.MathlibView.prime n
theorem cleanPrimeRefl : ∀ n:Nat, Peanlib.MathlibView.prime n↔Peanlib.MathlibView.prime n := fun _=>Iff.rfl
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (clean,raw,out) in [(`Peanlib.PrimeNthSemantic.cleanCountRefl,`Peanlib.PrimeNthSemantic.RawBelowEq,`Peanlib.PrimeNthSemantic.rawToCleanCount),(`Peanlib.PrimeNthSemantic.cleanPrimeRefl,`Peanlib.PrimeNthSemantic.RawPrimeEquiv,`Peanlib.PrimeNthSemantic.rawToCleanPrime)] do
    let some (.thmInfo h) := env.find? clean | throwError "missing clean reflexivity"
    let t := mkConst raw
    let .ok true := Kernel.isDefEq env {} h.type t | throwError "raw prime/count interpretation mismatch"
    addDecl (.thmDecl {name:=out,levelParams:=[],type:=t,value:=mkConst clean})

theorem actualCountEq (n : Nat) : Nat.primeCounting' n = countBelow n :=
  (rawToCleanCount n).trans (Peanlib.PrimeCountingView.countBelowEq n)
theorem actualPrimePA (n : Nat) : Nat.Prime n ↔ nPrime n :=
  (rawToCleanPrime n).trans ((Peanlib.MathlibView.primeIff n).symm.trans (nPrimeIff n).symm)

-- The actual noncomputable nth is represented through the generic native
-- infinite-order enumeration laws, not any named PrimeCounting headline.
theorem rawNthGraph (n : Nat) : Nth n (Nat.nth Nat.Prime n) := by
  let p := Nat.nth Nat.Prime n
  have hp : Nat.Prime p := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hc : Nat.primeCounting' p=n := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  apply charReverse laws
  intro deny
  exact deny ((actualPrimePA p).mp hp)
    ((nPrimeBelowIff (countTotal laws) p n).mpr (hc.symm.trans (actualCountEq p)))

theorem representedNth {n p : Nat} (h : Nth n p) : p=Nat.nth Nat.Prime n :=
  nthUnique laws h (rawNthGraph n)

abbrev RawCount : Prop := ∀ n : Nat, Nat.primeCounting' (Nat.nth Nat.Prime n)=n
abbrev RawPrime : Prop := ∀ n : Nat, Nat.Prime (Nat.nth Nat.Prime n)
abbrev RawBound : Prop := ∀ n : Nat, n+2≤Nat.nth Nat.Prime n
abbrev CodedCount : Prop := ∀ n p : Nat, Nth n p→B p n
abbrev CodedPrime : Prop := ∀ n p : Nat, Nth n p→nPrime p
abbrev CodedBound : Prop := ∀ n p : Nat, Nth n p→nle (n+2) p

theorem rawCountToCoded (h : RawCount) : CodedCount := by
  intro n p hp
  have eq := representedNth hp
  have e := (h n).symm.trans (actualCountEq (Nat.nth Nat.Prime n))
  exact (nPrimeBelowIff (countTotal laws) p n).mpr (e.trans (congrArg countBelow eq.symm))

theorem codedCountToRaw (h : CodedCount) : RawCount := by
  intro n
  let p := Nat.nth Nat.Prime n
  have e := (nPrimeBelowIff (countTotal laws) p n).mp (h n p (rawNthGraph n))
  exact (actualCountEq p).trans e.symm

theorem rawPrimeToCoded (h : RawPrime) : CodedPrime := by
  intro n p hp
  have eq := representedNth hp
  exact (actualPrimePA p).mp (eq.symm ▸ h n)

theorem codedPrimeToRaw (h : CodedPrime) : RawPrime := by
  intro n
  exact (actualPrimePA _).mpr (h n _ (rawNthGraph n))

theorem rawBoundToCoded (h : RawBound) : CodedBound := by
  intro n p hp
  have eq := representedNth hp
  exact (nleIff _ _).mpr (eq.symm ▸ h n)

theorem codedBoundToRaw (h : CodedBound) : RawBound := by
  intro n
  exact (nleIff _ _).mp (h n _ (rawNthGraph n))

theorem countEquivalence : RawCount↔CodedCount := ⟨rawCountToCoded,codedCountToRaw⟩
theorem primeEquivalence : RawPrime↔CodedPrime := ⟨rawPrimeToCoded,codedPrimeToRaw⟩
theorem boundEquivalence : RawBound↔CodedBound := ⟨rawBoundToCoded,codedBoundToRaw⟩

theorem codedCountTarget : CodedCount := fun _ _ h=>countProjection laws h
theorem codedPrimeTarget : CodedPrime := fun _ _ h=>primeProjection laws h
theorem codedBoundTarget : CodedBound := fun _ _ h=>nthBound laws h

theorem constructiveWitness : ∀ n : Nat, ∃ p : Nat,Nth n p := nthWitnessExists laws
theorem total : TotalLaw := nthTotal laws
theorem unique : ∀ n p q : Nat,Nth n p→Nth n q→p=q := fun _ _ _=>nthUnique laws

end Peanlib.PrimeNthSemantic
#print axioms Peanlib.PrimeNthSemantic.rawCountToCoded
#print axioms Peanlib.PrimeNthSemantic.codedCountToRaw
#print axioms Peanlib.PrimeNthSemantic.rawPrimeToCoded
#print axioms Peanlib.PrimeNthSemantic.codedPrimeToRaw
#print axioms Peanlib.PrimeNthSemantic.rawBoundToCoded
#print axioms Peanlib.PrimeNthSemantic.codedBoundToRaw
#print axioms Peanlib.PrimeNthSemantic.countEquivalence
#print axioms Peanlib.PrimeNthSemantic.primeEquivalence
#print axioms Peanlib.PrimeNthSemantic.boundEquivalence
#print axioms Peanlib.PrimeNthSemantic.codedCountTarget
#print axioms Peanlib.PrimeNthSemantic.codedPrimeTarget
#print axioms Peanlib.PrimeNthSemantic.codedBoundTarget
#print axioms Peanlib.PrimeNthSemantic.constructiveWitness
#print axioms Peanlib.PrimeNthSemantic.total
#print axioms Peanlib.PrimeNthSemantic.unique
