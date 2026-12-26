namespace Peanlib.MersenneView
open Peanlib.Compare

def mersenneVal (n : Nat) := Nat.pow 2 n-1

abbrev TotalPower : Prop := ∀ a n, nEx (nTrace (fun _ x=>x*a) n)

theorem powerTotal : TotalPower := by
  intro a n deny
  apply Replay.exportedNegative
  intro total remaining
  exact total a n deny

theorem mersenneGraph (n : Nat) : nTrace (fun _ x=>x*2) n (mersenneVal n+1) := by
  apply (nPowerIff powerTotal 2 n _).mpr
  unfold mersenneVal
  exact (Nat.add_comm _ _).trans (addSub (Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos 1))))

end Peanlib.MersenneView
