import ZModBridge
import Lean.Util.CollectAxioms

namespace Peanlib.ZModExtBridge
open Peanlib.ZModBridge Peanlib.Compare

def zneg (n : Nat) : ZMod n → ZMod n := Nat.casesOn n Int.neg (fun n a => ⟨(n.succ-a.val)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zsub (n : Nat) : ZMod n → ZMod n → ZMod n := Nat.casesOn n Int.sub (fun n a b => ⟨((n.succ-b.val)+a.val)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)

theorem posNegVal {n : Nat} (a : ZMod n) (h : 0 < n) :
    (zneg n a).val = (n-a.val)%n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => rfl

theorem posSubVal {n : Nat} (a b : ZMod n) (h : 0 < n) :
    (zsub n a b).val = ((n-b.val)+a.val)%n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => rfl

abbrev subRel (a b r : Nat) := (b ≤ a → b+r=a) ∧ (a ≤ b → r=0)
theorem subRealize (a b : Nat) : subRel a b (a-b) :=
  ⟨fun h => addSub h,fun h => subZero h⟩

theorem posValEq {n : Nat} (a b : ZMod n) (h : 0 < n) : a.val = b.val ↔ a=b := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => exact ⟨fun e => by apply Fin.eq_of_val_eq; exact e,congrArg Fin.val⟩

theorem posZeroVal {n : Nat} (h : 0 < n) : (zzero n).val = 0 := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => rfl

theorem absNeg (a : Int) : (Int.neg a).natAbs = a.natAbs := by
  cases a with
  | ofNat a => exact Int.natAbs_negOfNat a
  | negSucc a => rfl

theorem allMulVal {n : Nat} (a b : ZMod n) :
    (zmul n a b).val = (a.val*b.val)%n := by
  cases n with
  | zero => exact (absMul a b).trans (modZero _).symm
  | succ n => rfl

def zcastTo (m n : Nat) : ZMod m → ZMod n := 
  ZMod.val.match_1 (fun m => ZMod m → ZMod n) m
    (fun _ => Nat.casesOn n id (fun n a => @Fin.intCast n.succ ⟨fun e => Nat.noConfusion e⟩ a))
    (fun m a => zcast n (ZMod.val a))

theorem posCastTo {m n : Nat} (a : ZMod m) (h : 0 < m) :
    zcastTo m n a = zcast n a.val := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ m => rfl

end Peanlib.ZModExtBridge