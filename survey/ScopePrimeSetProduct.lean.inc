namespace Peanlib.ScopeListSum

abbrev primeDistinctCard (n : Nat) := (cleanPrimeFactorsList n).dedup.length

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

theorem factorDedupNodup (l : List Nat) : l.dedup.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]; exact List.Pairwise.cons h ih
    · rw [if_neg h]; exact ih

theorem factorDedupSublist (l : List Nat) : List.Sublist l.dedup l := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a l ih =>
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]; exact List.Sublist.cons_cons a ih
    · rw [if_neg h]; exact List.Sublist.cons a ih

theorem factorDedupEqNodup {l : List Nat} (h : l.Nodup) : l.dedup=l := by
  induction h with
  | nil => rfl
  | @cons a l all h ih =>
    rw [factorDedupStep,ih]
    exact if_pos all

theorem factorProdMapId (l : List Nat) : prodNat (l.map id)=prodNat l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a*·) ih
end Peanlib.ScopeListSum
