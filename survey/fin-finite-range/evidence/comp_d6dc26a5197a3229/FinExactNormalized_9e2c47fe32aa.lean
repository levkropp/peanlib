import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_9e2c47fe32aa : ∀ {n : Nat} {p q : Fin n}, Peanlib.FinAboveSupport.predAboveClean p = Peanlib.FinAboveSupport.predAboveClean q ↔ p = q := by
  intro n p q
  have certificate := Replay.arithmetic p.val q.val (Peanlib.FinAboveSupport.predAboveClean p p.castSucc).val (Peanlib.FinAboveSupport.predAboveClean q p.castSucc).val (Peanlib.FinAboveSupport.predAboveClean p q.castSucc).val (Peanlib.FinAboveSupport.predAboveClean q q.castSucc).val (Peanlib.FinAboveSupport.predAboveGraph p p.castSucc) (Peanlib.FinAboveSupport.predAboveGraph q p.castSucc) (Peanlib.FinAboveSupport.predAboveGraph p q.castSucc) (Peanlib.FinAboveSupport.predAboveGraph q q.castSucc)
  exact Iff.intro (fun h => Fin.eq_of_val_eq (certificate (congrArg (fun f => (f p.castSucc).val) h) (congrArg (fun f => (f q.castSucc).val) h))) (fun h => congrArg Peanlib.FinAboveSupport.predAboveClean h)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_9e2c47fe32aa
