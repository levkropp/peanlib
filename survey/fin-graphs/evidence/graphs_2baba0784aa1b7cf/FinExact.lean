import GraphSupport
import Arithmetic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Logic.Denumerable
import Mathlib.NumberTheory.ArithmeticFunction.Misc
namespace Peanlib.FinGraphs
set_option maxHeartbeats 8000000
theorem exact_1 : type_of% @SimplexCategory.len_mk := by
  intro x0
  have certificate := Replay.arithmetic x0
  exact ( certificate )

end Peanlib.FinGraphs
#print axioms Peanlib.FinGraphs.exact_1
