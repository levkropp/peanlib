import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import RatSquareSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_4615d8c3b446 : ∀ (n1 n2 : Int) (d1 d2 : Nat) (hd1 : d1≠0) (hd2 : d2≠0) (hnd1 : Nat.Coprime n1.natAbs d1) (hnd2 : Nat.Coprime n2.natAbs d2) (h12 : Nat.Coprime n1.natAbs d2) (h21 : Nat.Coprime n2.natAbs d1), Peanlib.RatProductBridge.rmul Replay.arithmetic.1 (⟨n1,d1,hd1,hnd1⟩ : Rat) (⟨n2,d2,hd2,hnd2⟩ : Rat)=(⟨Int.mul n1 n2,d1*d2,Peanlib.RatProductBridge.productDenNe (⟨n1,d1,hd1,hnd1⟩ : Rat) (⟨n2,d2,hd2,hnd2⟩ : Rat),(((Peanlib.RatProductBridge.productGcd Replay.arithmetic.1 (⟨n1,d1,hd1,hnd1⟩ : Rat) (⟨n2,d2,hd2,hnd2⟩ : Rat)).symm.trans (congrArg₂ Nat.mul h12 h21)))⟩ : Rat) := by
  intro n1 n2 d1 d2 hd1 hd2 hnd1 hnd2 h12 h21
  have certificate := Replay.arithmetic 
  exact by
    have e := Peanlib.RatSquareSupport.productFields certificate.1 (⟨n1,d1,hd1,hnd1⟩ : Rat) (⟨n2,d2,hd2,hnd2⟩ : Rat) h12 h21
    exact Peanlib.RatCoreBridge.ratFields e.1 e.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4615d8c3b446
