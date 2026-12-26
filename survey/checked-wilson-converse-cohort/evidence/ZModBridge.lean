import Mathlib.Data.ZMod.Basic
import GraphHost
import Lean.Util.CollectAxioms
namespace Peanlib.ZModBridge
open Peanlib.Compare

def zcast (n : Nat) : Nat → ZMod n := Nat.casesOn n Int.ofNat (fun n a => ⟨a % n.succ, Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zzero (n : Nat) : ZMod n := Nat.casesOn n (Int.ofNat 0) (fun n => ⟨0, Nat.succ_pos n⟩)
def zone (n : Nat) : ZMod n := Nat.casesOn n (Int.ofNat 1) (fun n => ⟨1 % n.succ, Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zmul (n : Nat) : ZMod n → ZMod n → ZMod n := Nat.casesOn n Int.mul (fun n a b => ⟨(a.val*b.val)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zadd (n : Nat) : ZMod n → ZMod n → ZMod n := Nat.casesOn n Int.add (fun n a b => ⟨(a.val+b.val)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)

abbrev remRel (a m r : Nat) : Prop :=
  (m = 0 → r = a) ∧ (0 < m → r < m ∧ ∃ q : Nat, m*q+r=a)
theorem remRealize (a m : Nat) : remRel a m (a%m) := by
  constructor
  · intro h; subst m; exact modZero a
  · intro h; exact ⟨Nat.mod_lt _ h, a/m, splitNat h a⟩

theorem posVal {n : Nat} (a : ZMod n) (h : 0 < n) : a.val < n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => exact a.isLt

theorem posCastVal {n : Nat} (a : ZMod n) (h : 0 < n) : zcast n a.val = a ↔ a.val % n = a.val := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => exact ⟨congrArg Fin.val, fun e => by apply Fin.eq_of_val_eq; exact e⟩

-- The integer branch is not a finite residue. Equality of natural casts at
-- modulus zero is nevertheless ordinary Nat equality, not equality of absolute values of arbitrary Int.
theorem castEq {n a b : Nat} : zcast n a = zcast n b ↔ a % n = b % n := by
  cases n with
  | zero =>
    rw [modZero a,modZero b]
    exact ⟨fun e => Int.ofNat.inj e, congrArg Int.ofNat⟩
  | succ n => exact ⟨congrArg Fin.val, fun e => by apply Fin.eq_of_val_eq; exact e⟩

theorem castZero {n a : Nat} : zcast n a = zzero n ↔ a % n = 0 := by
  cases n with
  | zero =>
    rw [modZero a]
    exact ⟨fun e => Int.ofNat.inj e, congrArg Int.ofNat⟩
  | succ n => exact ⟨congrArg Fin.val, fun e => by apply Fin.eq_of_val_eq; exact e⟩

theorem posMulVal {n : Nat} (a b : ZMod n) (h : 0 < n) :
    (zmul n a b).val = (a.val*b.val)%n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => rfl

theorem posAddVal {n : Nat} (a b : ZMod n) (h : 0 < n) :
    (zadd n a b).val = (a.val+b.val)%n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => rfl

theorem posOfNe {n : Nat} (h : n ≠ 0) : 0 < n := Nat.pos_of_ne_zero h

theorem castVal (n a : Nat) : (zcast n a).val = a % n := by
  cases n with
  | zero => exact (modZero a).symm
  | succ n => rfl

theorem oneVal (n : Nat) : (zone n).val = 1 % n := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem absMul (a b : Int) : (Int.mul a b).natAbs = a.natAbs * b.natAbs := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => rfl
    | negSucc b => exact Int.natAbs_negOfNat (a * b.succ)
  | negSucc a =>
    cases b with
    | ofNat b => exact Int.natAbs_negOfNat (a.succ * b)
    | negSucc b => rfl

end Peanlib.ZModBridge