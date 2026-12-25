import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_ed700047490c : type_of% @Fin.rev_succAbove := by
  intro n p i
  have certificate := Replay.arithmetic n p.val i.val p.rev.val i.rev.val (p.succAbove i).val ((p.succAbove i)).rev.val (p.rev.succAbove i.rev).val ((Peanlib.SubgraphSupport.subGraph (n+1) (Nat.succ p.val)).1 p.isLt) ((Peanlib.SubgraphSupport.subGraph n (Nat.succ i.val)).1 i.isLt) (Peanlib.FinAboveSupport.aboveGraph p i) ((Peanlib.SubgraphSupport.subGraph (n+1) (Nat.succ (p.succAbove i).val)).1 (p.succAbove i).isLt) (Peanlib.FinAboveSupport.aboveGraph p.rev i.rev)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_ed700047490c
