import Replay
import PrimeDivisorFold
namespace Peanlib.PrimeDivisorFold
open Peanlib.ScopeListSum
universe u
theorem certLow : PrimeLowerLaw := by
  intro p hp no
  exact Replay.exportedNegative (fun low _=>low p hp no)
theorem certProper : ProperLaw := by
  intro p d hp no
  exact Replay.exportedNegative (fun _ rest=>rest (fun law _=>law p d hp no))
theorem certFull : FullLaw := by
  intro p d hp no
  exact Replay.exportedNegative (fun _ rest=>rest (fun _ law=>law p d hp no))

theorem exactProperProd : ∀ {α:Type u} [CommMonoid α] {p:Nat} {f:Nat→α}, factorPrime p → foldP f (propList p)=f 1 := by
  intro α mon p f hp
  exact primeProperProduct certLow certProper hp
theorem exactProd : ∀ {α:Type u} [CommMonoid α] {p:Nat} {f:Nat→α}, factorPrime p → foldP f (divList p)=f p*f 1 := by
  intro α mon p f hp
  exact primeProduct certLow certFull hp
theorem exactProperSum : ∀ {α:Type u} [AddCommMonoid α] {p:Nat} {f:Nat→α}, factorPrime p → foldS f (propList p)=f 1 := by
  intro α mon p f hp
  exact primeProperSum certLow certProper hp
theorem exactSum : ∀ {α:Type u} [AddCommMonoid α] {p:Nat} {f:Nat→α}, factorPrime p → foldS f (divList p)=f p+f 1 := by
  intro α mon p f hp
  exact primeSum certLow certFull hp
end Peanlib.PrimeDivisorFold
#print axioms Peanlib.PrimeDivisorFold.exactProperProd
#print axioms Peanlib.PrimeDivisorFold.exactProd
#print axioms Peanlib.PrimeDivisorFold.exactProperSum
#print axioms Peanlib.PrimeDivisorFold.exactSum
