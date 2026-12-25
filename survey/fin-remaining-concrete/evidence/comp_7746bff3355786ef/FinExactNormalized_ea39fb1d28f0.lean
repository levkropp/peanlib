import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_ea39fb1d28f0 : ∀ {n : Nat} [inst : NeZero n] (i : Fin (n+1)), (i.succ.succAbove (⟨1%(n+1),Nat.mod_lt 1 (Nat.zero_lt_succ n)⟩ : Fin (n+1))) = (i.succAbove (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)).succ := by
  intro n inst i
  have certificate := Replay.arithmetic i.val (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val (⟨1%(n+1),Nat.mod_lt 1 (Nat.zero_lt_succ n)⟩ : Fin (n+1)).val (i.succAbove (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)).val (i.succ.succAbove (⟨1%(n+1),Nat.mod_lt 1 (Nat.zero_lt_succ n)⟩ : Fin (n+1))).val (Peanlib.FinAboveSupport.aboveGraph i (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)) (Peanlib.FinAboveSupport.aboveGraph i.succ (⟨1%(n+1),Nat.mod_lt 1 (Nat.zero_lt_succ n)⟩ : Fin (n+1))) ((Peanlib.Compare.splitUnique (Nat.mod_lt 1 (Nat.zero_lt_succ n)) (Nat.succ_lt_succ (Nat.pos_of_ne_zero inst.out)) ((Peanlib.SubgraphSupport.splitNat (Nat.zero_lt_succ n) 1).trans ((Nat.zero_add 1).symm.trans (congrArg (·+1) (Nat.mul_zero (n+1)).symm)))).2.trans (congrArg Nat.succ (Nat.zero_mod n)).symm)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_ea39fb1d28f0
