import PrimeNativePA
namespace Peanlib.PrimeNativeExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimeNativeView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem primeIff {p:Nat} : factorPrime p ↔ CleanGenericPrime p := by
  apply Stable.take; intro deny; apply Peanlib.PrimeNativePA.laws
  intro law _; exact deny ((nBiIff (primePAIff p) (gppIff p)).mp (law p))
theorem primeImpl {p:Nat} (h:factorPrime p) : CleanGenericPrime p := primeIff.mp h
theorem irredNat (a:Nat) : factorPrime a ↔ factorPrime a := by
  apply Stable.take; intro deny; apply Peanlib.PrimeNativePA.laws
  intro _ law; exact deny ((nBiIff (primePAIff a) (irIff a)).mp (law a)).symm
theorem irredPrime {p:Nat} : factorPrime p ↔ CleanGenericPrime p := (irredNat p).trans primeIff
end Peanlib.PrimeNativeExact
#print axioms Peanlib.PrimeNativeExact.primeIff
#print axioms Peanlib.PrimeNativeExact.primeImpl
#print axioms Peanlib.PrimeNativeExact.irredNat
#print axioms Peanlib.PrimeNativeExact.irredPrime
