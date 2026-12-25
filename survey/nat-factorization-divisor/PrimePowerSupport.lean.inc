namespace Peanlib.Compare
-- Bounded existence with a nonstrict natural bound, reduced to the checked strict window.
instance boundedLEStable (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) : Stable (∃ k, k≤n ∧ P k) :=
  ⟨fun h => (splitWindow P n.succ).elim (fun ⟨k,lt,p⟩ => ⟨k,Nat.le_of_lt_succ lt,p⟩)
    (fun no => False.elim (h (fun ⟨k,le,p⟩ => no ⟨k,Nat.lt_succ_of_le le,p⟩)))⟩
end Peanlib.Compare
