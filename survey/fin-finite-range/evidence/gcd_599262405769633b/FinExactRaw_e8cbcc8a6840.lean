import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_e8cbcc8a6840 : type_of% @Fin.rev_surjective := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val ((x0) - ((x1.val) + (1:Nat))) ((x0) - (((x0) - ((x1.val) + (1:Nat))) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) ((x1.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) (((x0) - ((x1.val) + (1:Nat))) + (1:Nat))) ( x1.isLt )
  exact ⟨x1.rev, Fin.eq_of_val_eq certificate⟩
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_e8cbcc8a6840
