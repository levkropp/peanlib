import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatSignedAbsSupport
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_55d9f46fa7fe : ∀ q : Rat, Peanlib.NNRatSignedAbsSupport.rabs q=(⟨Peanlib.NNRatSignedAbsSupport.iabs q.num,q.den,q.den_nz,(Eq.mpr (congrArg (fun z : Int => Nat.Coprime z.natAbs q.den) (Peanlib.NNRatSignedAbsSupport.intAbsRealize q.num)) q.reduced)⟩ : Rat) := by
  intro q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatCoreBridge.ratFields ((Peanlib.NNRatSignedAbsSupport.absFields certificate q).1.trans (Peanlib.NNRatSignedAbsSupport.intAbsRealize q.num).symm) (Peanlib.NNRatSignedAbsSupport.absFields certificate q).2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_55d9f46fa7fe
