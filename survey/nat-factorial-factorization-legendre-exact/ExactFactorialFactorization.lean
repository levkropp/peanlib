import ExactLegendre
import Mathlib.Data.Nat.Choose.Factorization
namespace Peanlib.FactorialFactorizationExact
open Peanlib.LegendreExact Peanlib.ScopeListSum Peanlib.DigitTelescopeExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

def primeDecision (p:Nat) : Decidable (cleanPrime p) :=
  @decidable_of_iff' _ _ ((ValMulPA.MathlibView.primeIff p).symm.trans
    (ValMulPA.ValuationView.primeBoundIff p)) (ValMulPA.ValuationView.boundDecision p)

def scalarFactor (n p:Nat) : Nat := @ite Nat (cleanPrime p) (primeDecision p) (cleanVal p n) 0

theorem scalarFactorEq (n p:Nat) (hp:cleanPrime p) : scalarFactor n p=cleanVal p n := by
  unfold scalarFactor
  exact if_pos hp

theorem factorization_factorial {p:Nat} (hp:cleanPrime p) : ∀ {n b:Nat},
    DigitLenPA.Compare.floorLog p n<b → scalarFactor (cleanFac n) p=cleanIcoSum p n b := by
  intro n b h
  rw [scalarFactorEq _ _ hp]
  exact @Peanlib.LegendreExact.padicValNat_factorial p n b ⟨hp⟩ h

theorem sub_one_mul_factorization_factorial {n p:Nat} (hp:cleanPrime p) :
    (p-1)*scalarFactor (cleanFac n) p=n-sumNat (cleanDigits p n) := by
  rw [scalarFactorEq _ _ hp]
  exact @Peanlib.LegendreExact.sub_one_mul_padicValNat_factorial p ⟨hp⟩ n
end Peanlib.FactorialFactorizationExact
#print axioms Peanlib.FactorialFactorizationExact.factorization_factorial
#print axioms Peanlib.FactorialFactorizationExact.sub_one_mul_factorization_factorial
