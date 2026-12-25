import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_8c9ef859cf4e : type_of% @Fin.val_cast_of_lt := by
  intro n inst a h
  have certificate := Replay.arithmetic n a (a%n) h (Peanlib.SubgraphSupport.modGraph a n)
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_8c9ef859cf4e
