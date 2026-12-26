import RootFactorSupport
import CarryLowReplay
import CarryHighReplay
import RelPrimeReplay
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
namespace RootExtract.CarryRelPrime
open RootExtract.Compare RootExtract.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem addModCarryExact : ∀ (a b c:Nat), (a+b)%c + (if c≤a%c+b%c then c else 0)=a%c+b%c := by
  intro a b c
  by_cases h:c≤a%c+b%c
  · rw [if_pos h]
    have all (u v:Nat) (hu:nRem a c u) (hv:nRem b c v) : RootExtract.Compare.nle c (u+v) := by
      rw [(nmodIff _ _ _).mp hu,(nmodIff _ _ _).mp hv]
      exact (nleIff _ _).mpr h
    exact CarryHighReplay.exportedNegative a b c all ((a+b)%c) (a%c) (b%c) ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl)
  · rw [if_neg h,Nat.add_zero]
    have hl : a%c+b%c<c := Nat.lt_of_not_ge h
    have all (u v:Nat) (hu:nRem a c u) (hv:nRem b c v) : RootExtract.Compare.nle (u+v).succ c := by
      rw [(nmodIff _ _ _).mp hu,(nmodIff _ _ _).mp hv]
      exact (nltIff _ _).mpr hl
    exact CarryLowReplay.exportedNegative a b c all ((a+b)%c) (a%c) (b%c) ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl)
theorem coprimeRelPrimeExact : ∀ {m n:Nat}, Nat.gcd m n=1 ↔ (∀ d:Nat,d∣m→d∣n→@IsUnit Nat factorMonoid d) := by
  intro m n
  have raw := RelPrimeReplay.exportedNegative m n (Nat.gcd m n) ((nGcdIff m n (Nat.gcd m n)).mpr rfl)
  have eq : (Nat.gcd m n=1) ↔ (∀ d:Nat,d∣m→d∣n→d=1) :=
    ((nBiIff (forall_congr' (fun d:Nat=>imp_congr (nDvdIff d m) (imp_congr (nDvdIff d n) Iff.rfl))) Iff.rfl).mp raw).symm
  exact eq.trans (forall_congr' (fun d:Nat=>imp_congr Iff.rfl (imp_congr Iff.rfl (factorUnitOne d).symm)))
end RootExtract.CarryRelPrime
#print axioms RootExtract.CarryRelPrime.addModCarryExact
#print axioms RootExtract.CarryRelPrime.coprimeRelPrimeExact
