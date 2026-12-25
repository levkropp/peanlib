import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_259fb03c4ba5 : ∀ {n : Nat} (p : Fin n) (i : Fin (n+1)), ((Peanlib.FinAboveSupport.predAboveClean p i)).rev = (Peanlib.FinAboveSupport.predAboveClean p.rev i.rev) := by
  intro n p i
  have certificate := Replay.arithmetic n p.val i.val p.rev.val i.rev.val (Peanlib.FinAboveSupport.predAboveClean p i).val ((Peanlib.FinAboveSupport.predAboveClean p i)).rev.val (Peanlib.FinAboveSupport.predAboveClean p.rev i.rev).val ((Peanlib.SubgraphSupport.subGraph n (Nat.succ p.val)).1 p.isLt) ((Peanlib.SubgraphSupport.subGraph (n+1) (Nat.succ i.val)).1 i.isLt) (Peanlib.FinAboveSupport.predAboveGraph p i) ((Peanlib.SubgraphSupport.subGraph n (Nat.succ (Peanlib.FinAboveSupport.predAboveClean p i).val)).1 (Peanlib.FinAboveSupport.predAboveClean p i).isLt) (Peanlib.FinAboveSupport.predAboveGraph p.rev i.rev)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_259fb03c4ba5
