import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {n : Nat} {i j : Fin (n+1)} (_h:i.val≤j.val) (_hj:j≠Fin.last n), i.val≤j.val := by
  intro x0 x1 x2 x3 x4
  have certificate := Replay.arithmetic x0 x1.val x2.val ( x1.isLt ) ( x2.isLt ) ( x3 ) (fun h0 => ( x4 ) (Fin.eq_of_val_eq ( h0 )))
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
