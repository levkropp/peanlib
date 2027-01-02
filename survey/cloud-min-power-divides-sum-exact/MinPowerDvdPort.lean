import DvdPowerPort
import Mathlib.Algebra.Ring.Divisibility.Basic
namespace Peanlib.CloudMinPowerDvd
open Peanlib.CloudDvdPower
universe u
private theorem minLeL (a b:Nat) : min a b≤a := by
  change (if a≤b then a else b)≤a
  by_cases h:a≤b
  · rw [if_pos h]
  · rw [if_neg h]
    cases Nat.le_total a b with
    | inl he=>exact False.elim (h he)
    | inr he=>exact he
private theorem minLeR (a b:Nat) : min a b≤b := by
  change (if a≤b then a else b)≤b
  by_cases h:a≤b
  · rw [if_pos h];exact h
  · rw [if_neg h]
theorem minDvdAdd {A:Type u} [Semiring A] {a b c:A} {m n:Nat}
    (ha:c^m∣a) (hb:c^n∣b) : c^(min m n)∣a+b := by
  obtain ⟨u,hu⟩ := powerDvd c (minLeL m n)
  obtain ⟨v,hv⟩ := powerDvd c (minLeR m n)
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  refine ⟨u*r+v*s,?_⟩
  rw [hr,hs,hu,hv,mul_assoc,mul_assoc,mul_add]
#print axioms minDvdAdd
end Peanlib.CloudMinPowerDvd
