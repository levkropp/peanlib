import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_eb261d61e0c7 : ∀ (q : Rat), Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero q → (Peanlib.NNRatLiftSupport.nnTo q).val=q := by
  intro q h
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)) (Peanlib.RatCoreBridge.nnden (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)) (Peanlib.RatCoreBridge.nnden (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)) (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ).val.reduced)
  exact by
    have e : Peanlib.NNRatLiftSupport.nnTo q=(⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ) := by
        apply Subtype.ext
        change Peanlib.NNRatLiftSupport.rmax (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ).val Peanlib.RatCoreBridge.rzero = (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ).val
        unfold Peanlib.NNRatLiftSupport.rmax
        split
        · rename_i hh; have e := certificate ((Peanlib.RatOrderBridge.nnNonposRaw (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)).mp hh); exact congrArg Subtype.val (Peanlib.RatCoreBridge.nnZeroOfAbsDen e.1 e.2).symm
        · rfl
    exact congrArg Subtype.val e
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_eb261d61e0c7
