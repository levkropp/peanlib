import RatPowerSupport
import NNRatAdditionSupport
import NNRatDivisionExtras
namespace Peanlib.RatScientificSupport
open Peanlib.RatPowerCompare Peanlib.RatPowerSupport Peanlib.RatCoreBridge
open Peanlib.RatSignedNormalizeBridge Peanlib.RatNormalizeBridge Peanlib.RatAdditionBridge Peanlib.NNRatDivisionExtras

abbrev PosCert := ∀ a : Nat, nle 1 a → ∀ n x : Nat, PowG a n x → nle 1 x
abbrev SciCert := nPair Total PosCert

theorem sciTotal (cert : SciCert) : Total := fun a n no => cert (fun t _ => t a n no)
theorem posSide (cert : SciCert) : PosCert := fun a ha n x h no => cert (fun _ p => p a ha n x h no)

theorem denPos10 (cert : SciCert) (e : Nat) : 0<Nat.pow 10 e :=
  (nltIff 0 _).mp (posSide cert 10 ((nltIff 0 10).mpr (by decide)) e _ ((nPowerIff (sciTotal cert) 10 e _).mpr rfl))

def rsci (cert : SciCert) (m : Nat) (s : Bool) (e : Nat) : Rat :=
  if s then maybeNorm (Int.ofNat m) (Nat.pow 10 e) (Nat.gcd m (Nat.pow 10 e))
    (fun h => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun d : Nat => 0<d) h) (denPos10 cert e))) rfl
  else rnat (m*Nat.pow 10 e)

theorem sciNonneg (cert : SciCert) (m : Nat) (s : Bool) (e : Nat) : rle rzero (rsci cert m s e) := by
  unfold rsci
  split
  · rw [maybeNormEq, normSignedNat]
    exact normNonneg _ _
  · exact (nnNat _).property

theorem sciEq (cert : SciCert) (m : Nat) (s : Bool) (e : Nat) : rsci cert m s e=rsci cert m s e := rfl
end Peanlib.RatScientificSupport
#print axioms Peanlib.RatScientificSupport.sciTotal
#print axioms Peanlib.RatScientificSupport.denPos10
#print axioms Peanlib.RatScientificSupport.rsci
#print axioms Peanlib.RatScientificSupport.sciNonneg
#print axioms Peanlib.RatScientificSupport.sciEq
