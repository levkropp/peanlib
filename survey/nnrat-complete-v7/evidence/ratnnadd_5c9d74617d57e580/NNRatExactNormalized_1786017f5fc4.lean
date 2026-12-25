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
theorem exact_1786017f5fc4 : ∀ {p q : Rat}, Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero q → Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero p → Peanlib.NNRatLiftSupport.nnTo (Peanlib.RatAdditionBridge.radd Replay.arithmetic.1 q p)=Peanlib.RatAdditionBridge.nnadd Replay.arithmetic.1 (Peanlib.NNRatLiftSupport.nnTo q) (Peanlib.NNRatLiftSupport.nnTo p) := by
  intro p q hq hp
  have certificate := Replay.arithmetic 
  exact by
    let qq : Peanlib.RatCoreBridge.NNQ := ⟨q,hq⟩
    let pp : Peanlib.RatCoreBridge.NNQ := ⟨p,hp⟩
    have eq := Peanlib.NNRatSubSupport.liftRealize certificate.2 qq
    have ep := Peanlib.NNRatSubSupport.liftRealize certificate.2 pp
    have es := Peanlib.NNRatSubSupport.liftRealize certificate.2 (Peanlib.RatAdditionBridge.nnadd certificate.1 qq pp)
    change Peanlib.NNRatLiftSupport.nnTo (Peanlib.RatAdditionBridge.nnadd certificate.1 qq pp).val=Peanlib.RatAdditionBridge.nnadd certificate.1 (Peanlib.NNRatLiftSupport.nnTo qq.val) (Peanlib.NNRatLiftSupport.nnTo pp.val)
    rw [eq,ep]
    exact es
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_1786017f5fc4
