import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2d61e54e8c3c : ∀ {p q : Peanlib.RatCoreBridge.NNQ}, p.val=q.val → p=q := by
  intro p q h
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum p) (Peanlib.RatCoreBridge.nnden p) (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q)
  exact by
    have h1 := certificate ⟨congrArg (fun r : Rat => r.num.natAbs) h, congrArg Rat.den h⟩
    exact Peanlib.RatCoreBridge.nnFields h1.1 h1.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_2d61e54e8c3c
