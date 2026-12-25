import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_2b1c5f2745ab : ∀ {n : Nat} (p : Fin n) (i : Fin (n+1)), (Peanlib.FinAboveSupport.predAboveClean p.rev i) = ((Peanlib.FinAboveSupport.predAboveClean p i.rev)).rev := by
  intro n p i
  have certificate := Replay.arithmetic n p.val i.val p.rev.val i.rev.val (Peanlib.FinAboveSupport.predAboveClean p.rev i).val (Peanlib.FinAboveSupport.predAboveClean p i.rev).val ((Peanlib.FinAboveSupport.predAboveClean p i.rev)).rev.val ((Peanlib.SubgraphSupport.subGraph n (Nat.succ p.val)).1 p.isLt) ((Peanlib.SubgraphSupport.subGraph (n+1) (Nat.succ i.val)).1 i.isLt) (Peanlib.FinAboveSupport.predAboveGraph p.rev i) (Peanlib.FinAboveSupport.predAboveGraph p i.rev) ((Peanlib.SubgraphSupport.subGraph n (Nat.succ (Peanlib.FinAboveSupport.predAboveClean p i.rev).val)).1 (Peanlib.FinAboveSupport.predAboveClean p i.rev).isLt)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_2b1c5f2745ab
