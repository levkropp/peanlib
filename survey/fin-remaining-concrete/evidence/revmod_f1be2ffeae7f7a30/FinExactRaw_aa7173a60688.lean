import GraphSupport
import Arithmetic
import Mathlib.Algebra.Group.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_aa7173a60688 : type_of% @Fin.rev_sub := by
  intro n a b
  have certificate := Replay.arithmetic n a.val b.val (n-b.val) a.rev.val ((n-b.val+a.val)/n) (a-b).val (a-b).rev.val (a.rev+b).val (by have h := (Peanlib.SubgraphSupport.subGraph n (Nat.succ a.val)).1 a.isLt; exact (Nat.add_assoc a.val a.rev.val 1).trans ((congrArg (a.val + ·) (Nat.add_comm a.rev.val 1)).trans ((Nat.add_assoc a.val 1 a.rev.val).symm.trans h)))  ((Peanlib.SubgraphSupport.subGraph n b.val).1 (Nat.le_of_lt b.isLt)) (by have h := (Peanlib.SubgraphSupport.subGraph n (Nat.succ (a-b).val)).1 (a-b).isLt; exact (Nat.add_assoc (a-b).val (a-b).rev.val 1).trans ((congrArg ((a-b).val + ·) (Nat.add_comm (a-b).rev.val 1)).trans ((Nat.add_assoc (a-b).val 1 (a-b).rev.val).symm.trans h))) (a-b).rev.isLt (Peanlib.SubgraphSupport.splitNat (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt) (n-b.val+a.val)) (Peanlib.SubgraphSupport.modGraph (a.rev.val+b.val) n)
  exact Fin.eq_of_val_eq certificate.symm
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_aa7173a60688
