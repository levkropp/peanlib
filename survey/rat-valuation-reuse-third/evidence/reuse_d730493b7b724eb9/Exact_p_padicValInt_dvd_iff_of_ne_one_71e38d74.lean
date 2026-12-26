import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValInt_dvd_iff_of_ne_one_71e38d74 : ∀ {p : Nat}, p≠1 → ∀ (n : Nat) (a : Int), (Int.pow (Int.ofNat p) n) ∣ a ↔ a=0 ∨ n≤I p a := by
  intro p hp n a
  have h := Peanlib.Structural.original p n a.natAbs hp
  constructor
  · intro e
    exact (h.mp ((dvdPowAbs p n a).mp e)).elim (fun e => .inl ((absZero a).mp e)) Or.inr
  · intro e
    apply (dvdPowAbs p n a).mpr
    exact h.mpr (e.elim (fun e => .inl ((absZero a).mpr e)) Or.inr)
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValInt_dvd_iff_of_ne_one_71e38d74
