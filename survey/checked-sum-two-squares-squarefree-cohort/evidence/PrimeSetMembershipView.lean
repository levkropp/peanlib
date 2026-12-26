import PrimeSetMembershipProof
import Mathlib.Data.Nat.PrimeFin
import Lean.Util.CollectAxioms
namespace Peanlib.PrimeSetView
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

def cleanPrimeSetMem (n p : Nat) := p∈(cleanPrimeFactorsList n).dedup
theorem cleanPrimeSetMemIff (n p : Nat) : cleanPrimeSetMem n p ↔ factorPrime p ∧ p∣n ∧ n≠0 :=
  (factorDedupMem p (cleanPrimeFactorsList n)).trans digits_exact_mem_prime
#print axioms cleanPrimeSetMem
#print axioms cleanPrimeSetMemIff
end Peanlib.PrimeSetView
