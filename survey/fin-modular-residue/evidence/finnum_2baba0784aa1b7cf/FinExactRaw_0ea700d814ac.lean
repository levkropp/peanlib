import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_0ea700d814ac : type_of% @Fin.coe_natCast_eq_mod := by
  intro m n inst
  have certificate := Replay.arithmetic (n%m)
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_0ea700d814ac
