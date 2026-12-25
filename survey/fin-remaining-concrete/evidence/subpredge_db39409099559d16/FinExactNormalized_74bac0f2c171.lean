import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_74bac0f2c171 : ∀ {n : Nat} {a b : Fin (n+1)} (hb : b ≠ Fin.last n) (h : a.val≤b.val), (n-b.val+a.val)%n = ((n+1)-b.val+a.val)%(n+1)-1 := by
  intro n a b hb h
  have certificate := Replay.arithmetic (n+1) n a.val b.val ((n+1)-b.val) (n-b.val) ((((n+1)-b.val+a.val)%(n+1)+n)-(n+1)) (((n+1)-b.val+a.val)%(n+1)) ((n-b.val+a.val)%n) h rfl b.isLt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (fun e => hb (Fin.eq_of_val_eq e))) ((Peanlib.SubgraphSupport.subGraph (n+1) b.val).1 (Nat.le_of_lt b.isLt)) ((Peanlib.SubgraphSupport.subGraph n b.val).1 (Nat.le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (fun e => hb (Fin.eq_of_val_eq e))))) (Peanlib.SubgraphSupport.modGraph ((n+1)-b.val+a.val) (n+1)) (Peanlib.SubgraphSupport.modGraph (n-b.val+a.val) n) (Peanlib.SubgraphSupport.subGraph ((((n+1)-b.val+a.val)%(n+1))+n) (n+1))
  exact by
    let r := ((n+1)-b.val+a.val)%(n+1)
    have H (k : Nat) : r+k-(1+k)=r-1 := by
      induction k with
      | zero => rfl
      | succ k ih => exact (Nat.succ_sub_succ_eq_sub (r+k) (1+k)).trans ih
    exact certificate.trans ((congrArg (fun d => r+n-d) (Nat.add_comm n 1)).trans (H n))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_74bac0f2c171
