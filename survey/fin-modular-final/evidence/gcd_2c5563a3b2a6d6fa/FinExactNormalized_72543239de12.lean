import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_72543239de12 : ∀ {_x0 : Nat} (_x1 : Fin (Nat.succ _x0)), (_x1.val ≤ (_x0 % (Nat.succ _x0))) := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val ((x0) % ((x0) + (1:Nat))) ((x0) - ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (x0) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) ((x0) + (1:Nat))) ( x1.isLt )
  exact ( certificate )
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_72543239de12
