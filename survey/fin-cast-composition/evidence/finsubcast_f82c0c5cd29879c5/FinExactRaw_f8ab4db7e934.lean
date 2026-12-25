import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_f8ab4db7e934 : type_of% @Fin.val_sub_castLT_of_le := by
  intro n m a b ha h
  have certificate := Replay.arithmetic m n a.val b.val (m-b.val) (n-b.val) (a.val-b.val) ((m-b.val+a.val)%m) ((n-b.val+a.val)%n) a.isLt ha ((Peanlib.SubgraphSupport.subGraph m b.val).1 (Nat.le_of_lt b.isLt)) ((Peanlib.SubgraphSupport.subGraph n b.val).1 (Nat.le_trans h (Nat.le_of_lt ha))) (Peanlib.SubgraphSupport.modGraph (m-b.val+a.val) m) (Peanlib.SubgraphSupport.modGraph (n-b.val+a.val) n) ((Peanlib.SubgraphSupport.subGraph a.val b.val).1 h)
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_f8ab4db7e934
