import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValInt_eq_zero_of_not_dvd_0e0d5de8 : ∀ {p : Nat} {z : Int}, ¬ (Int.ofNat p) ∣ z → I p z = 0 := by
  intro p z h
  exact Peanlib.Structural.original p z.natAbs (fun d => h ((dvdAbs p z).mpr d))
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValInt_eq_zero_of_not_dvd_0e0d5de8
