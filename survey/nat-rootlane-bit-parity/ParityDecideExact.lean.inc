namespace Peanlib.ParityExtra
open Peanlib.Compare Peanlib.BitView Peanlib.ScopeListSum
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

theorem codeParityDecide (n : Nat) : (decide (n%2=1)).toNat=n%2 := by
  cases parityCases n with
  | inl h => rw [h];rfl
  | inr h => rw [h];rfl

theorem exact : ∀ n : Nat, Nat.bit (decide (n%2=1)) (n >>> 1)=n := by
  intro n
  rw [codeBit]
  change 2*(n/2)+(decide (n%2=1)).toNat=n
  rw [codeParityDecide]
  exact Peanlib.Structural.original n
end Peanlib.ParityExtra
#print axioms Peanlib.ParityExtra.exact
