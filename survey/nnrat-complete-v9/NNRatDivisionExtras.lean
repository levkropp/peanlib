import NNRatDivisionSupport
namespace Peanlib.NNRatDivisionExtras
open Peanlib.RatCoreBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge
set_option linter.deprecated false

theorem normSignedNat (n d : Nat) : normSigned (Int.ofNat n) d=normNat n d := by
  unfold normSigned normNat
  split
  · rfl
  · rename_i hn
    split
    · rename_i h
      have h' : n.gcd d=1 := h
      rw [dif_pos h']
    · rename_i h
      have h' : n.gcd d≠1 := h
      rw [dif_neg h']
      rfl

theorem normNatReduced (q : NNQ) : normNat (nnnum q) (nnden q)=q.val := by
  have h : nnden q ≠ 0 := q.val.den_nz
  have g : (nnnum q).gcd (nnden q)=1 := q.val.reduced
  unfold normNat
  rw [dif_neg h,dif_pos g]
  exact ratFields (nnNumInt q) rfl
end Peanlib.NNRatDivisionExtras
#print axioms Peanlib.NNRatDivisionExtras.normSignedNat
#print axioms Peanlib.NNRatDivisionExtras.normNatReduced
