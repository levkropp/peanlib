import GraphSupport
import Arithmetic
import SubCastBound
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d94525aadda2 : ∀ {n m : Nat} {a b : Fin m} (ha : a.val<n) (h : b.val≤a.val), (⟨(n-b.val+a.val)%n,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) ha)⟩ : Fin n) = (⟨(m-b.val+a.val)%m,Peanlib.FinSubCastBound.bound a.isLt b.isLt ha h⟩ : Fin n) := by
  intro n m a b ha h
  have certificate := Replay.arithmetic m n a.val b.val (m-b.val) (n-b.val) (a.val-b.val) ((m-b.val+a.val)%m) ((n-b.val+a.val)%n) a.isLt ha ((Peanlib.SubgraphSupport.subGraph m b.val).1 (Nat.le_of_lt b.isLt)) ((Peanlib.SubgraphSupport.subGraph n b.val).1 (Nat.le_trans h (Nat.le_of_lt ha))) (Peanlib.SubgraphSupport.modGraph (m-b.val+a.val) m) (Peanlib.SubgraphSupport.modGraph (n-b.val+a.val) n) ((Peanlib.SubgraphSupport.subGraph a.val b.val).1 h)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_d94525aadda2
