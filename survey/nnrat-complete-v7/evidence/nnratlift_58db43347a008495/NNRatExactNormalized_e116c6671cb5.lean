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
theorem exact_e116c6671cb5 : ∀ {p : Rat} {q : Peanlib.RatCoreBridge.NNQ}, Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero p → (Peanlib.RatOrderBridge.nnle q (Peanlib.NNRatLiftSupport.nnTo p) ↔ Peanlib.RatCoreBridge.rle q.val p) := by
  intro p q h
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum (⟨p,h⟩ : Peanlib.RatCoreBridge.NNQ)) (Peanlib.RatCoreBridge.nnden (⟨p,h⟩ : Peanlib.RatCoreBridge.NNQ)) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum (⟨p,h⟩ : Peanlib.RatCoreBridge.NNQ)) (Peanlib.RatCoreBridge.nnden (⟨p,h⟩ : Peanlib.RatCoreBridge.NNQ)) (⟨p,h⟩ : Peanlib.RatCoreBridge.NNQ).val.reduced)
  exact by
    have e : Peanlib.NNRatLiftSupport.nnTo p=(⟨p,h⟩ : Peanlib.RatCoreBridge.NNQ) := by
        apply Subtype.ext
        change Peanlib.NNRatLiftSupport.rmax (⟨p,h⟩ : Peanlib.RatCoreBridge.NNQ).val Peanlib.RatCoreBridge.rzero = (⟨p,h⟩ : Peanlib.RatCoreBridge.NNQ).val
        unfold Peanlib.NNRatLiftSupport.rmax
        split
        · rename_i hh; have e := certificate ((Peanlib.RatOrderBridge.nnNonposRaw (⟨p,h⟩ : Peanlib.RatCoreBridge.NNQ)).mp hh); exact congrArg Subtype.val (Peanlib.RatCoreBridge.nnZeroOfAbsDen e.1 e.2).symm
        · rfl
    change Peanlib.RatCoreBridge.rle q.val (Peanlib.NNRatLiftSupport.nnTo p).val ↔ Peanlib.RatCoreBridge.rle q.val p
    rw [congrArg Subtype.val e]
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_e116c6671cb5
