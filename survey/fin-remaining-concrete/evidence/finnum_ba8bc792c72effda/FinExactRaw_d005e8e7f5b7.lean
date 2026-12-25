import GraphSupport
import Arithmetic
import Mathlib.Algebra.Group.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d005e8e7f5b7 : type_of% @Fin.lt_add_one_of_succ_lt := by
  intro n inst a h
  have certificate := Replay.arithmetic 
  exact by
    have one := certificate n 1 (1%n) (Nat.lt_of_le_of_lt (Nat.le_add_left 1 a.val) h) (Peanlib.SubgraphSupport.modGraph 1 n)
    have sum := certificate n (a.val+1) ((a.val+1)%n) h (Peanlib.SubgraphSupport.modGraph (a.val+1) n)
    exact (show a.val < (a.val+1%n)%n from (congrArg (fun z => (a.val+z)%n) one).symm ▸ (sum.symm ▸ Nat.lt_succ_self a.val))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_d005e8e7f5b7
