import ZModPrimeFiniteExact
import Mathlib.Data.Nat.PrimeFin
namespace Peanlib.ZModPrimeFinite
theorem factorDedupStep (a : Nat) (l : List Nat) :
    (a::l).dedup=(if ∀ y∈l.dedup,a≠y then a::l.dedup else l.dedup) := rfl

theorem factorDedupMem (p : Nat) (l : List Nat) : p∈l.dedup ↔ p∈l := by
  induction l with
  | nil => exact Iff.rfl
  | cons a l ih =>
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]
      constructor
      · intro hm
        cases hm with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail a (ih.mp ht)
      · intro hm
        cases hm with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail a (ih.mpr ht)
    · rw [if_neg h]
      have ha : a∈l.dedup := by
        let : Decidable (a∈l.dedup) := factorsMemDec a _
        apply Decidable.byContradiction
        intro nh
        exact h (fun y hy e=>nh (Eq.mpr (congrArg (fun t=>t∈l.dedup) e) hy))
      constructor
      · intro hm; exact List.Mem.tail a (ih.mp hm)
      · intro hm
        cases hm with
        | head => exact ha
        | tail _ ht => exact ih.mpr ht


def cleanPrimeSetMem (n p:Nat) : Prop := p∈(cleanPrimeFactorsList n).dedup
theorem cleanPrimeSetMemFacts {n p:Nat} (h:cleanPrimeSetMem n p) : factorPrime p∧p∣n :=
  let r := (digits_exact_mem_prime (n:=n) (p:=p)).mp ((factorDedupMem p (cleanPrimeFactorsList n)).mp h)
  ⟨r.1,r.2.1⟩
end Peanlib.ZModPrimeFinite
#print axioms Peanlib.ZModPrimeFinite.cleanPrimeSetMem
#print axioms Peanlib.ZModPrimeFinite.cleanPrimeSetMemFacts
