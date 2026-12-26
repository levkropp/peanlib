import Replay
import PrimePowerDivisorFold
namespace Peanlib.PrimePowerDivisorFold
open Peanlib.ScopeListSum Peanlib.PrimeDivisorFold
universe u
theorem certApp : AppendLaw := by
  intro a b n y no
  exact Replay.exportedNegative (fun app _=>app a b n y no)
theorem certLow : PrimeLowerLaw := by
  intro p hp no
  exact Replay.exportedNegative (fun _ rest=>rest (fun low _=>low p hp no))
theorem certDvd : PowerDivisorLaw := by
  intro p k d hp no
  apply Replay.exportedNegative
  intro _ rest; apply rest; intro _ rest; apply rest
  intro law _; exact law p k d hp no
theorem certMono : PowerMonoLaw := by
  intro p j k x y hp hj hx hy no
  apply Replay.exportedNegative
  intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest
  intro law _; exact law p j k x y hp hj hx hy no
theorem certStrict : PowerStrictLaw := by
  intro p j k x y hp hj hx hy no
  apply Replay.exportedNegative
  intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest
  intro law _; exact law p j k x y hp hj hx hy no
theorem certPos : PowerPosLaw := by
  intro p hp k x hx no
  apply Replay.exportedNegative
  intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest
  intro _ law; exact law p hp k x hx no

theorem exactProperProd : ∀ {α:Type u} [CommMonoid α] {k p:Nat} {f:Nat→α}, factorPrime p → foldP f (propList (Nat.pow p k))=foldP (fun x=>f (Nat.pow p x)) (List.range k) := by
  intro α mon k p f hp
  exact properPowProduct certApp certLow certDvd certStrict certPos hp
theorem exactProd : ∀ {α:Type u} [CommMonoid α] {k p:Nat} {f:Nat→α}, factorPrime p → foldP f (divList (Nat.pow p k))=foldP (fun x=>f (Nat.pow p x)) (List.range (k+1)) := by
  intro α mon k p f hp
  exact fullPowProduct certApp certLow certDvd certMono certStrict certPos hp
theorem exactProperSum : ∀ {α:Type u} [AddCommMonoid α] {k p:Nat} {f:Nat→α}, factorPrime p → foldS f (propList (Nat.pow p k))=foldS (fun x=>f (Nat.pow p x)) (List.range k) := by
  intro α mon k p f hp
  exact properPowSum certApp certLow certDvd certStrict certPos hp
theorem exactSum : ∀ {α:Type u} [AddCommMonoid α] {k p:Nat} {f:Nat→α}, factorPrime p → foldS f (divList (Nat.pow p k))=foldS (fun x=>f (Nat.pow p x)) (List.range (k+1)) := by
  intro α mon k p f hp
  exact fullPowSum certApp certLow certDvd certMono certStrict certPos hp
end Peanlib.PrimePowerDivisorFold
#print axioms Peanlib.PrimePowerDivisorFold.exactProperProd
#print axioms Peanlib.PrimePowerDivisorFold.exactProd
#print axioms Peanlib.PrimePowerDivisorFold.exactProperSum
#print axioms Peanlib.PrimePowerDivisorFold.exactSum
