import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {n m : Nat} (h:n=m) (a:Fin m), Fin.cast h.symm a=Fin.cast h.symm a := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1 x3.val ( x2 ) ( x3.isLt )
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
