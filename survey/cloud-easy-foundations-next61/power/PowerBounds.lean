import GraphBridge
import Mathlib.Tactic.NormNum.Irrational
namespace Peanlib.PowerBounds
open Peanlib.Compare
set_option maxHeartbeats 12000000
theorem monoPower {a b d : Nat} (h : a≤b) : Nat.pow a d≤Nat.pow b d :=
  (nleIff _ _).mp (Replay.exportedNegative a b ((nleIff _ _).mpr h) d _ _
    ((nPowerIff Peanlib.Checked.power_total.exportedNegative a d _).mpr rfl)
    ((nPowerIff Peanlib.Checked.power_total.exportedNegative b d _).mpr rfl))
theorem notPowerBounds {n k d : Nat}
    (hl : Nat.pow k d < n) (hr : n < Nat.pow (k+1) d) {m : Nat} : n ≠ Nat.pow m d := by
  intro h
  rw [h] at hl hr
  have hkm : k<m := Nat.lt_of_not_ge (fun e=>Nat.not_lt_of_ge (monoPower (d:=d) e) hl)
  have hmk : m<k+1 := Nat.lt_of_not_ge (fun e=>Nat.not_lt_of_ge (monoPower (d:=d) e) hr)
  exact Nat.not_lt_of_ge (Nat.succ_le_of_lt hkm) hmk
end Peanlib.PowerBounds
#print axioms Peanlib.PowerBounds.notPowerBounds
