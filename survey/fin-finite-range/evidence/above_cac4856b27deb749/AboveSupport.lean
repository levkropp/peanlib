import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinAboveSupport
set_option autoImplicit false
theorem aboveGraph {n : Nat} (p : Fin (n+1)) (i : Fin n) :
    (i.val < p.val → (p.succAbove i).val = i.val) ∧
    (p.val ≤ i.val → (p.succAbove i).val = Nat.succ i.val) := by
  constructor
  · intro h
    unfold Fin.succAbove
    exact congrArg Fin.val (if_pos (show i.castSucc < p from h))
  · intro h
    unfold Fin.succAbove
    exact congrArg Fin.val (if_neg (show ¬ i.castSucc < p from Nat.not_lt_of_ge h))
end Peanlib.FinAboveSupport
#print axioms Peanlib.FinAboveSupport.aboveGraph