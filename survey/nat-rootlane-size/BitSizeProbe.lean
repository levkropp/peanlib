import GraphBridge
import Mathlib.Data.Nat.Size
import Lean.Util.CollectAxioms
namespace Peanlib.ScopeListSum
open Peanlib.Compare
theorem digitDecrease {b n : Nat} (hb : 2 ≤ b) (hn : 0<n) : n/b<n := by
  apply Nat.lt_of_not_ge
  intro h
  have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
  have split := splitNat bp n
  have qle : n+n ≤ n/b+n/b := Nat.add_le_add h h
  have dle : n/b+n/b ≤ b*(n/b) := by
    have a := Nat.mul_le_mul_right (n/b) hb
    rw [show 2*(n/b)=(n/b)+(n/b) from (Nat.succ_mul 1 _).trans (congrArg (fun x=>x+n/b) (Nat.one_mul _))] at a
    exact a
  have rle : b*(n/b) ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  have bad := Nat.le_trans (Nat.le_trans qle dle) rle
  exact Nat.not_lt_of_ge bad ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

def logFuel : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => bif Nat.ble 2 n then (logFuel k (n/2)).succ else 0

theorem logFuelCongr (f g n : Nat) (hf : n≤f) (hg : n≤g) : logFuel f n=logFuel g n := by
  induction f generalizing g n with
  | zero =>
    cases n with
    | zero => cases g <;> rfl
    | succ n => exact False.elim (Nat.not_succ_le_zero _ hf)
  | succ f ih =>
    cases g with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => exact False.elim (Nat.not_succ_le_zero _ hg)
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          have qlt := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n.succ)
          exact congrArg Nat.succ (ih g ((n+2)/2) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le qlt hf)) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le qlt hg)))

theorem logFuelCore (f n : Nat) :
    logFuel f n = Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0) (fun _ ih n=>Bool.rec 0 (ih (n/2)).succ (Nat.ble 2 n)) f n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    change (bif Nat.ble 2 n then (logFuel f (n/2)).succ else 0) =
      Bool.rec 0 ((Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0) (fun _ ih n=>Bool.rec 0 (ih (n/2)).succ (Nat.ble 2 n)) f (n/2)).succ) (Nat.ble 2 n)
    rw [ih]
    cases Nat.ble 2 n <;> rfl

theorem logFuelEq (n : Nat) : logFuel n n=Nat.log2 n := logFuelCore n n

theorem log2TwoStepClean (n : Nat) : Nat.log2 (n+2)=Nat.log2 ((n+2)/2)+1 := by
  have qlt := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n.succ)
  have eqf := logFuelCongr (n+1) ((n+2)/2) ((n+2)/2) (Nat.le_of_lt_succ qlt) (Nat.le_refl _)
  exact (logFuelEq (n+2)).symm.trans (congrArg Nat.succ (eqf.trans (logFuelEq ((n+2)/2))))

def bitMeasure (n : Nat) : Nat := if n=0 then 0 else n.log2.succ

theorem bitMeasureDecrease (n : Nat) (h : n≠0) : bitMeasure (n>>>1)<bitMeasure n := by
  cases n with
  | zero => exact False.elim (h rfl)
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have hs : n+2≠0 := fun h=>by cases h
      have log := log2TwoStepClean n
      change bitMeasure ((n+2)/2)<bitMeasure (n+2)
      unfold bitMeasure
      rw [if_neg hs,log]
      by_cases q : (n+2)/2=0
      · rw [if_pos q]; exact Nat.zero_lt_succ _
      · rw [if_neg q]; exact Nat.lt_succ_self _


end Peanlib.ScopeListSum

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

#print axioms Peanlib.BitView.cleanSize
#print axioms Peanlib.BitView.codeSize
open Lean in
run_cmd do
  let env ← getEnv
  IO.println (match Kernel.isDefEq env {} (mkConst ``Nat.size) (mkConst ``Peanlib.BitView.cleanSize) with | .ok true => true | _=>false)
