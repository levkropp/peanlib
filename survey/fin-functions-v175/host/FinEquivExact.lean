import Replay
import FinTableSupport
import Mathlib.Data.Fin.Embedding
namespace Peanlib.FinEquivExact
set_option maxHeartbeats 0
theorem exact_equiv_iff_eq {n m : Nat} : Nonempty (Fin m ≃ Fin n) ↔ m = n := by
  constructor
  · intro h
    rcases h with ⟨e⟩
    have cert := Replay.exportedNegative
    have hm : m ≤ n := Peanlib.FinTable.leOfInjective cert e.toFun (fun _ _ h => calc
      _ = e.invFun (e.toFun _) := (e.left_inv _).symm
      _ = e.invFun (e.toFun _) := congrArg e.invFun h
      _ = _ := e.left_inv _)
    have hn : n ≤ m := Peanlib.FinTable.leOfInjective cert e.invFun (fun _ _ h => calc
      _ = e.toFun (e.invFun _) := (e.right_inv _).symm
      _ = e.toFun (e.invFun _) := congrArg e.toFun h
      _ = _ := e.right_inv _)
    exact Nat.le_antisymm hm hn
  · intro h
    cases h
    exact ⟨Equiv.refl _⟩
end Peanlib.FinEquivExact
#print axioms Peanlib.FinEquivExact.exact_equiv_iff_eq

