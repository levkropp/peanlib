import TinyNative
namespace Peanlib.TinyExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.TinyView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem a1 : A1 := by
  apply Stable.take; intro deny; apply Peanlib.TinyNative.laws
  intro claim _remaining
  exact deny claim
theorem a2 : A2 := by
  apply Stable.take; intro deny; apply Peanlib.TinyNative.laws
  intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem a3 : A3 := by
  apply Stable.take; intro deny; apply Peanlib.TinyNative.laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem a4 : A4 := by
  apply Stable.take; intro deny; apply Peanlib.TinyNative.laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem coverLaw : Cover := by
  apply Stable.take; intro deny; apply Peanlib.TinyNative.laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem succLaw : SuccInj := by
  apply Stable.take; intro deny; apply Peanlib.TinyNative.laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem halfLaw : Half := by
  apply Stable.take; intro deny; apply Peanlib.TinyNative.laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem dvdLaw : DvdAnti := by
  apply Stable.take; intro deny; apply Peanlib.TinyNative.laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem primeOneLaw : PrimeOne := by
  apply Stable.take; intro deny; apply Peanlib.TinyNative.laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem primeTwoLaw : PrimePA 2 := by
  apply Stable.take; intro deny; apply Peanlib.TinyNative.laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem primeThreeLaw : PrimePA 3 := by
  apply Stable.take; intro deny; apply Peanlib.TinyNative.laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored claim
  exact deny claim
theorem oneLt {n:Nat} [Nat.AtLeastTwo n] : 1<n := (nLtIff _ _).mp (a1 n ((nLeIff _ _).mpr (Nat.AtLeastTwo.prop (n:=n))))
theorem neOne {n:Nat} [Nat.AtLeastTwo n] : n≠1 := a2 n ((nLeIff _ _).mpr (Nat.AtLeastTwo.prop (n:=n)))
theorem neZero (n:Nat) [Nat.AtLeastTwo n] : @NeZero Nat (⟨0⟩ : Zero Nat) n := ⟨a3 n ((nLeIff _ _).mpr (Nat.AtLeastTwo.prop (n:=n)))⟩
theorem subNeZero (n:Nat) [Nat.AtLeastTwo n] : @NeZero Nat (⟨0⟩ : Zero Nat) (n-1) := ⟨a4 n (n-1) ((nLeIff _ _).mpr (Nat.AtLeastTwo.prop (n:=n))) ((nsubIff _ _ _).mpr rfl)⟩
theorem cover {m n:Nat} : CovBy m n ↔ m+1=n := (nBiIff (covIff m n) (Iff.rfl)).mp (coverLaw m n)
theorem succInj : Function.Injective Nat.succ := by intro m n h; exact succLaw m n h
theorem half {n m:Nat} : m≤n/2 ↔ (m:Int)*2≤n := by
  have h := (nBiIff (nLeIff m (n/2)) (nLeIff (2*m) n)).mp (halfLaw n m (n/2) (quotGraphPA n 2))
  exact h.trans ⟨fun e=>(intOfNatLe (m*2) n).mpr (Eq.mp (congrArg (fun x:Nat=>x≤n) (Nat.mul_comm 2 m)) e),fun e=>Eq.mp (congrArg (fun x:Nat=>x≤n) (Nat.mul_comm m 2)) ((intOfNatLe (m*2) n).mp e)⟩
theorem dvdLeftInj : Function.Injective ((· ∣ ·) : Nat→Nat→Prop) := by
  intro a b e
  have ab : a∣b := Eq.mpr (congrFun e b) ⟨1,(Nat.mul_one b).symm⟩
  have ba : b∣a := Eq.mp (congrFun e a) ⟨1,(Nat.mul_one a).symm⟩
  exact dvdLaw a b ((nDvdIff a b).mpr ab) ((nDvdIff b a).mpr ba)
theorem primeOne (p:Nat) [Fact (factorPrime p)] : Fact (1<p) := ⟨(nLtIff _ _).mp (primeOneLaw p (primePAFromValue p Fact.out))⟩
theorem primeTwo : Fact (factorPrime 2) := ⟨primePAValue 2 primeTwoLaw⟩
theorem primeThree : Fact (factorPrime 3) := ⟨primePAValue 3 primeThreeLaw⟩
end Peanlib.TinyExact
#print axioms Peanlib.TinyExact.oneLt
#print axioms Peanlib.TinyExact.neOne
#print axioms Peanlib.TinyExact.neZero
#print axioms Peanlib.TinyExact.subNeZero
#print axioms Peanlib.TinyExact.cover
#print axioms Peanlib.TinyExact.succInj
#print axioms Peanlib.TinyExact.half
#print axioms Peanlib.TinyExact.dvdLeftInj
#print axioms Peanlib.TinyExact.primeOne
#print axioms Peanlib.TinyExact.primeTwo
#print axioms Peanlib.TinyExact.primeThree


