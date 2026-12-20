-- Use an importable, independently compiled Peanlib module with the
-- eleven.task.json / eleven.draft.json submission.
import Peanlib

open Peanlib.Checked

theorem elevenChecked : Peanlib.PAResult submission.target :=
  Peanlib.certify submission.verified

-- Peanlib's PA predicate writes the factorization in the opposite
-- orientation to Nat.dvd. The only conversion here is equality symmetry.
theorem elevenDivides (a b : Nat) (product : 11 ∣ a * b) (left : ¬ 11 ∣ a) : 11 ∣ b := by
  obtain ⟨k, hk⟩ := product
  have noLeft : ¬ ∃ t : Nat, 11 * t = a := by
    intro h
    obtain ⟨t, ht⟩ := h
    exact left ⟨t, ht.symm⟩
  obtain ⟨u, hu⟩ := submission.arithmetic a b ⟨k, hk.symm⟩ noLeft
  exact ⟨u, hu.symm⟩

#print axioms elevenChecked
#print axioms elevenDivides
