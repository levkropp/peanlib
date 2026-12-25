import GraphSupport
import Arithmetic
import SubCastBound
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_694894b1a303 : ∀ {n : Nat} {a b : Fin (n+1)} (ha : a ≠ Fin.last n) (h : b.val≤a.val), (⟨(n-b.val+a.val)%n,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun e => ha (Fin.eq_of_val_eq e))))⟩ : Fin n) = (⟨((n+1)-b.val+a.val)%(n+1),Peanlib.FinSubCastBound.bound a.isLt b.isLt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun e => ha (Fin.eq_of_val_eq e))) h⟩ : Fin n) := by
  intro n a b ha h
  have certificate := Replay.arithmetic (n+1) n a.val b.val ((n+1)-b.val) (n-b.val) (a.val-b.val) (((n+1)-b.val+a.val)%(n+1)) ((n-b.val+a.val)%n) a.isLt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun e => ha (Fin.eq_of_val_eq e))) ((Peanlib.SubgraphSupport.subGraph (n+1) b.val).1 (Nat.le_of_lt b.isLt)) ((Peanlib.SubgraphSupport.subGraph n b.val).1 (Nat.le_trans h (Nat.le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun e => ha (Fin.eq_of_val_eq e)))))) (Peanlib.SubgraphSupport.modGraph ((n+1)-b.val+a.val) (n+1)) (Peanlib.SubgraphSupport.modGraph (n-b.val+a.val) n) ((Peanlib.SubgraphSupport.subGraph a.val b.val).1 h)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_694894b1a303
