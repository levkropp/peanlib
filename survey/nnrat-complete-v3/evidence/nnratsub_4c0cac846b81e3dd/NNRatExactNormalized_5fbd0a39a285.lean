import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatAdditionSupport
import NNRatSubSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_5fbd0a39a285 : ∀ {a b : Peanlib.RatCoreBridge.NNQ}, Peanlib.RatOrderBridge.nnle b a → (Peanlib.NNRatLiftSupport.nnTo (Peanlib.RatAdditionBridge.rsub Replay.arithmetic.1 a.val b.val)).val = (Peanlib.RatAdditionBridge.rsub Replay.arithmetic.1 a.val b.val) := by
  intro a b h
  have certificate := Replay.arithmetic 
  exact by
    let z := Peanlib.RatAdditionBridge.rsub certificate.1 a.val b.val
    have ab : Peanlib.RatCoreBridge.nnnum b*Peanlib.RatCoreBridge.nnden a ≤ Peanlib.RatCoreBridge.nnnum a*Peanlib.RatCoreBridge.nnden b := by
      have e := (Peanlib.RatOrderBridge.nnLeRaw b a).mp h
      simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add] using e
    have hz := certificate.2.1 (Peanlib.RatCoreBridge.nnnum a) (Peanlib.RatCoreBridge.nnden a) (Peanlib.RatCoreBridge.nnnum b) (Peanlib.RatCoreBridge.nnden b) (Peanlib.RatOrderBridge.ipos z.num) (Peanlib.RatOrderBridge.ineg z.num) z.den (Peanlib.RatCoreBridge.denPos a.val) (Peanlib.RatCoreBridge.denPos b.val) ab (Peanlib.NNRatSubSupport.subCrossNat certificate.1 a b)
    have hnonneg : Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero z := by
      apply (Peanlib.RatOrderBridge.ratLeCross Peanlib.RatCoreBridge.rzero z).mpr
      change 0*z.den+Peanlib.RatOrderBridge.ineg z.num*1 ≤ 0*z.den+Peanlib.RatOrderBridge.ipos z.num*1
      simpa only [Nat.zero_mul,Nat.mul_one,Nat.zero_add] using hz
    let q : Peanlib.RatCoreBridge.NNQ := ⟨z,hnonneg⟩
    exact congrArg Subtype.val (Peanlib.NNRatSubSupport.liftRealize certificate.2.2 q)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_5fbd0a39a285
