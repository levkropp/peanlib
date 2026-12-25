import GraphSupport
import Arithmetic
import Mathlib.Order.Fin.Clamp
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_42357584c04b : ∀ {_x0 : Nat} {_x1 : Nat} {_x2 : Nat} (_x3 : (_x1 ≤ _x2)), ((min _x1 _x0) ≤ (min _x2 _x0)) := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1 x2 (min (x1) (x0)) (min (x2) (x0)) (Peanlib.SubgraphSupport.minGraph (x1) (x0)) (Peanlib.SubgraphSupport.minGraph (x2) (x0)) ( x3 )
  exact ( certificate )
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_42357584c04b
