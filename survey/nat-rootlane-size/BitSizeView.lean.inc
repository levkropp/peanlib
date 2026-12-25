namespace Peanlib.BitView
open Peanlib.ScopeListSum
def cleanSizeStep (n : Nat) (rec : (q : Nat) → InvImage (fun a b : Nat => a < b) bitMeasure q n → Nat) : Nat :=
  if h : n = 0 then 0 else (rec (n>>>1) (bitMeasureDecrease n h)).succ

def cleanSize (n : Nat) : Nat := WellFounded.Nat.fix bitMeasure cleanSizeStep n

theorem measureStep (n : Nat) (hn : n ≠ 0) : (bitMeasure (n>>>1)).succ = bitMeasure n := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      have hs : n+2 ≠ 0 := fun h => by cases h
      have log := log2TwoStepClean n
      have hq : (n+2)/2 ≠ 0 := by
        intro eq
        have e := Peanlib.Compare.splitNat (Nat.succ_pos 1) (n+2)
        rw [eq,Nat.mul_zero,Nat.zero_add] at e
        have bad : n+2 < 2 := by rw [← e]; exact Nat.mod_lt (n+2) (Nat.succ_pos 1)
        exact Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))) bad
      change (bitMeasure ((n+2)/2)).succ = bitMeasure (n+2)
      unfold bitMeasure
      rw [if_neg hs,if_neg hq,log]

theorem cleanSizeGo (f n : Nat) (h : bitMeasure n < f) :
    WellFounded.Nat.fix.go bitMeasure cleanSizeStep f n h = bitMeasure n := by
  induction f generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    by_cases hn : n=0
    · subst n
      rfl
    · change (if h' : n=0 then 0 else
        (WellFounded.Nat.fix.go bitMeasure cleanSizeStep f (n>>>1)
          (Nat.lt_of_lt_of_le (bitMeasureDecrease n h') (Nat.le_of_lt_succ h))).succ) = bitMeasure n
      rw [dif_neg hn]
      rw [ih]
      exact measureStep n hn

theorem codeSize (n : Nat) : cleanSize n = bitMeasure n :=
  cleanSizeGo _ n _
end Peanlib.BitView
