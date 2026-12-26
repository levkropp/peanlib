import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValInt_dvd_f55f0624 : ∀ {p : Nat} (a : Int), (Int.pow (Int.ofNat p) (I p a)) ∣ a := by
  intro p a
  apply (dvdPowAbs p (I p a) a).mpr
  exact ⟨Peanlib.ValuationView.divMaxPow a.natAbs p, (Peanlib.Structural.original p a.natAbs).symm⟩
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValInt_dvd_f55f0624
