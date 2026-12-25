import GraphSupport
import Arithmetic
import Mathlib.Data.Nat.Factorization.Defs
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ _n : Nat, (0:Nat)=0 := by
  intro x0
  have certificate := Replay.arithmetic 
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
