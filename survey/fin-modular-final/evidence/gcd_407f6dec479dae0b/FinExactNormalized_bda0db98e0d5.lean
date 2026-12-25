import GraphSupport
import Arithmetic
import CastSubSupport
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_bda0db98e0d5 : ∀ {n : Nat} {i j : Fin n} (hij : i.val < j.val), (⟨(n-i.val+j.val)%n, Peanlib.FinCastSubSupport.subModBound hij j.isLt⟩ : Fin (n-i.val)) ≠ (⟨0%(n-i.val), Nat.mod_lt 0 (Nat.lt_of_le_of_lt (Nat.zero_le ((n-i.val+j.val)%n)) (Peanlib.FinCastSubSupport.subModBound hij j.isLt))⟩ : Fin (n-i.val)) := by
  intro x0 x1 x2 x3 x4
  have certificate := Replay.arithmetic x0 x1.val x2.val ((x0) - (x1.val)) ((((x0) - (x1.val)) + (x2.val)) % (x0)) ((0:Nat) % ((x0) - (x1.val))) ((((x0) - (x1.val)) + (x2.val)) - (x0)) ((0:Nat) - ((x0) - (x1.val))) (Peanlib.SubgraphSupport.subGraph (x0) (x1.val)) (Peanlib.SubgraphSupport.modGraph (((x0) - (x1.val)) + (x2.val)) (x0)) (Peanlib.SubgraphSupport.modGraph (0:Nat) ((x0) - (x1.val))) (Peanlib.SubgraphSupport.subGraph (((x0) - (x1.val)) + (x2.val)) (x0)) (Peanlib.SubgraphSupport.subGraph (0:Nat) ((x0) - (x1.val))) ( x1.isLt ) ( x2.isLt ) ( x3 ) (by have fin_value_equality := congrArg Fin.val ( x4 ); exact fin_value_equality)
  exact ( certificate )
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_bda0db98e0d5
