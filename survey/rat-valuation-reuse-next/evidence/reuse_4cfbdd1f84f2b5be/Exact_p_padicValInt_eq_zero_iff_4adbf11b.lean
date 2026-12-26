import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValInt_eq_zero_iff_4adbf11b : ∀ {p : Nat} {z : Int}, I p z = 0 ↔ p = 1 ∨ z = 0 ∨ ¬ (Int.ofNat p) ∣ z := by
  intro p z
  have h := Peanlib.Structural.original p z.natAbs
  constructor
  · intro e
    cases h.mp e with
    | inl e => exact .inl e
    | inr e =>
      cases e with
      | inl q => exact .inr (.inl ((absZero z).mp q))
      | inr q => exact .inr (.inr (fun d => q ((dvdAbs p z).mp d)))
  · intro e
    apply h.mpr
    cases e with
    | inl e => exact .inl e
    | inr e =>
      cases e with
      | inl q => exact .inr (.inl ((absZero z).mpr q))
      | inr q => exact .inr (.inr (fun d => q ((dvdAbs p z).mpr d)))
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValInt_eq_zero_iff_4adbf11b
