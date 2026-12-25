import GraphSupport
import Arithmetic
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {n : Nat} (a b : Fin n), max a.val b.val = max a.val b.val := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val x2.val (max (x1.val) (x2.val)) (Peanlib.SubgraphSupport.maxGraph (x1.val) (x2.val)) ( x1.isLt ) ( x2.isLt )
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
