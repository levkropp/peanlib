import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import NNRatDivisionExtras
import Mathlib.Data.NNRat.Floor
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_f837548119a3 : ∀ (n d : Nat), (Rat.floor (Peanlib.NNRatDivisionSupport.nndiv Replay.arithmetic.1 (Peanlib.RatCoreBridge.nnNat n) (Peanlib.RatCoreBridge.nnNat d)).val).toNat=n/d := by
  intro n d
  have certificate := Replay.arithmetic 
  exact by
    have eDiv : Peanlib.NNRatDivisionSupport.nndiv certificate.1 (Peanlib.RatCoreBridge.nnNat n) (Peanlib.RatCoreBridge.nnNat d) = (Peanlib.RatNormalizeBridge.nnDivNat n d) := Subtype.ext ((Peanlib.RatDivisionBridge.rdivInt certificate.1 (Int.ofNat n) (Int.ofNat d)).trans (Peanlib.NNRatDivisionExtras.normSignedNat n d))
    let a := (Peanlib.RatNormalizeBridge.nnDivNat n d)
    have fcert := certificate.2.2 (Peanlib.RatCoreBridge.nnnum a) (Peanlib.RatCoreBridge.nnden a) (Peanlib.RatCoreBridge.nnnum a/Peanlib.RatCoreBridge.nnden a) (Peanlib.SubgraphSupport.divGraph (Peanlib.RatCoreBridge.nnnum a) (Peanlib.RatCoreBridge.nnden a))
    have f : Rat.floor a.val = Int.ofNat (Peanlib.RatCoreBridge.nnnum a/Peanlib.RatCoreBridge.nnden a) := by
      unfold Rat.floor
      split
      · rename_i h; exact (Peanlib.RatCoreBridge.nnNumInt a).symm.trans (congrArg Int.ofNat (fcert h).symm)
      · rw [← Peanlib.RatCoreBridge.nnNumInt a]; rfl
    have same : Peanlib.RatCoreBridge.nnnum a/Peanlib.RatCoreBridge.nnden a = n/d := by
      by_cases hd : d=0
      · have e := (congrArg (Peanlib.RatNormalizeBridge.nnDivNat n) hd).trans (Peanlib.RatNormalizeBridge.nnDivZero n)
        exact (congrArg (fun t => Peanlib.RatCoreBridge.nnnum t/Peanlib.RatCoreBridge.nnden t) e).trans ((Peanlib.SubgraphSupport.divGraph n d).1 hd).symm
      · have e := Peanlib.RatNormalizeBridge.nnDivScale n d hd
        exact (certificate.2.1 n d (Nat.gcd n d) (Peanlib.RatCoreBridge.nnnum a) (Peanlib.RatCoreBridge.nnden a) (n/d) (Peanlib.RatCoreBridge.nnnum a/Peanlib.RatCoreBridge.nnden a) e.1 (Peanlib.RatCoreBridge.denPos a.val) e.2.1 e.2.2 (Peanlib.SubgraphSupport.divGraph n d) (Peanlib.SubgraphSupport.divGraph (Peanlib.RatCoreBridge.nnnum a) (Peanlib.RatCoreBridge.nnden a))).symm
    have ef := congrArg (fun r : Peanlib.RatCoreBridge.NNQ => (Rat.floor r.val).toNat) eDiv
    have fn : (Rat.floor a.val).toNat = Peanlib.RatCoreBridge.nnnum a/Peanlib.RatCoreBridge.nnden a := congrArg Int.toNat f
    exact ef.trans (fn.trans same)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_f837548119a3
