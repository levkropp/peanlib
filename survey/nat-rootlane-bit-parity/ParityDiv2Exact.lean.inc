namespace Peanlib.ParityExtra
open Peanlib.Compare Peanlib.BitView Peanlib.ScopeListSum
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

theorem exact : ∀ n : Nat, Nat.div2 (n+1) = cond (Peanlib.BitView.cleanBodd n) (Nat.succ (Nat.div2 n)) (Nat.div2 n) := by
  intro n
  have cert := Replay.exportedNegative n ((n+1)/2) (n/2) (n%2) ((ndivIff (n+1) 2 ((n+1)/2)).mpr rfl) ((ndivIff n 2 (n/2)).mpr rfl) ((nmodIff n 2 (n%2)).mpr rfl)
  have h := codeBodd n
  rw [← h] at cert
  cases E : cleanBodd n with
  | false => rw [E] at cert; exact cert
  | true => rw [E] at cert; exact cert
end Peanlib.ParityExtra
#print axioms Peanlib.ParityExtra.exact
