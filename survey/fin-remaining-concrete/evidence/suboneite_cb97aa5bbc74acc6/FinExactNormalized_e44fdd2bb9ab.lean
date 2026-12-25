import GraphSupport
import Arithmetic
import Mathlib.Algebra.Group.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e44fdd2bb9ab : ∀ {n : Nat} (a : Fin (n+1)), ((n+1-1%(n+1)+a.val)%(n+1)) = if a=(⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) then n else a.val-1 := by
  intro n a
  have certificate := Replay.arithmetic n a.val (1%(n+1)) (n+1-1%(n+1)) ((n+1-1%(n+1)+a.val)%(n+1)) (a.val-1) a.isLt (Nat.mod_lt 1 (Nat.zero_lt_succ n)) (Nat.mod_lt _ (Nat.zero_lt_succ n)) ((Peanlib.SubgraphSupport.subGraph (n+1) (1%(n+1))).1 (Nat.le_of_lt (Nat.mod_lt 1 (Nat.zero_lt_succ n)))) (Peanlib.SubgraphSupport.modGraph 1 (n+1)) (Peanlib.SubgraphSupport.modGraph (n+1-1%(n+1)+a.val) (n+1)) (Peanlib.SubgraphSupport.subGraph a.val 1)
  exact by
    split
    · rename_i h; exact certificate.1 ((congrArg Fin.val h).trans (Nat.zero_mod (n+1)))
    · rename_i h; exact certificate.2 (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod (n+1)).symm)))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_e44fdd2bb9ab
