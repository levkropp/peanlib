import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_8a945e95bbae : type_of% @Fin.val_sub_castLT_of_lt := by
  intro n m a b hb h
  have certificate := Replay.arithmetic m n a.val b.val (m-b.val) (n-b.val) (((m-b.val+a.val)%m+n)-m) ((m-b.val+a.val)%m) ((n-b.val+a.val)%n) h b.isLt hb ((Peanlib.SubgraphSupport.subGraph m b.val).1 (Nat.le_of_lt b.isLt)) ((Peanlib.SubgraphSupport.subGraph n b.val).1 (Nat.le_of_lt hb)) (Peanlib.SubgraphSupport.modGraph (m-b.val+a.val) m) (Peanlib.SubgraphSupport.modGraph (n-b.val+a.val) n) (Peanlib.SubgraphSupport.subGraph (((m-b.val+a.val)%m)+n) m)
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_8a945e95bbae
