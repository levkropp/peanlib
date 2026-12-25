import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_3ae5749ac0fc : Nontrivial Peanlib.RatCoreBridge.NNQ := by
  have certificate := Replay.arithmetic 
  exact ⟨⟨Peanlib.RatCoreBridge.nnzero,Peanlib.RatCoreBridge.nnone,fun e => certificate (congrArg Peanlib.RatCoreBridge.nnnum e)⟩⟩
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_3ae5749ac0fc
