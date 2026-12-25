import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a9b0869b60c4 : type_of% @Fin.succAbove_left_inj := by
  intro n p q
  have certificate := Replay.arithmetic n p.val q.val p.isLt q.isLt
  exact Iff.intro (fun h => by
    have hn : p.val ≠ q.val → False := by
      intro e
      obtain ⟨i,hi,hd⟩ := certificate e
      let j : Fin n := ⟨i,hi⟩
      exact hd _ (p.succAbove j).isLt _ (q.succAbove j).isLt (Peanlib.FinAboveSupport.aboveGraph p j) (Peanlib.FinAboveSupport.aboveGraph q j) (congrArg (fun f => (f j).val) h)
    exact Fin.eq_of_val_eq (match Nat.decEq p.val q.val with | isTrue e => e | isFalse e => False.elim (hn e))) (fun h => congrArg Fin.succAbove h)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_a9b0869b60c4
