import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_58f55aa54ec5 : ∀ {n : Nat} {i : Fin (n+2)}, (Peanlib.FinAboveSupport.predAboveClean (Fin.last n) i) = if h : i=Fin.last (n+1) then Fin.last n else (⟨i.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => h (Fin.eq_of_val_eq e))⟩ : Fin (n+1)) := by
  intro n i
  have certificate := Replay.arithmetic n i.val (Peanlib.FinAboveSupport.predAboveClean (Fin.last n) i).val (Peanlib.FinAboveSupport.predAboveGraph (Fin.last n) i) i.isLt
  exact by
    split
    · rename_i h; exact Fin.eq_of_val_eq (certificate.1 (congrArg Fin.val h))
    · rename_i h; exact Fin.eq_of_val_eq (certificate.2 (fun e => h (Fin.eq_of_val_eq e)))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_58f55aa54ec5
