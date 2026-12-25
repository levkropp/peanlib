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
theorem exact_25cf142e384b : ∀ {q : Rat} {p : Peanlib.RatCoreBridge.NNQ}, Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero q → (Peanlib.RatOrderBridge.nnlt (Peanlib.NNRatLiftSupport.nnTo q) p ↔ Peanlib.RatCoreBridge.rlt q p.val) := by
  intro q p h
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)) (Peanlib.RatCoreBridge.nnden (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)) (Peanlib.RatCoreBridge.nnden (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)) (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ).val.reduced)
  exact by
    have e : Peanlib.NNRatLiftSupport.nnTo q=(⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ) := by
        apply Subtype.ext
        change Peanlib.NNRatLiftSupport.rmax (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ).val Peanlib.RatCoreBridge.rzero = (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ).val
        unfold Peanlib.NNRatLiftSupport.rmax
        split
        · rename_i hh; have e := certificate ((Peanlib.RatOrderBridge.nnNonposRaw (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)).mp hh); exact congrArg Subtype.val (Peanlib.RatCoreBridge.nnZeroOfAbsDen e.1 e.2).symm
        · rfl
    change Peanlib.RatCoreBridge.rlt (Peanlib.NNRatLiftSupport.nnTo q).val p.val ↔ Peanlib.RatCoreBridge.rlt q p.val
    rw [congrArg Subtype.val e]
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_25cf142e384b
