import GraphSupport
import Arithmetic
import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.Basic
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ n : Nat, n=n := by
  intro x0
  have certificate := Replay.arithmetic x0
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
