import Replay
import GraphHost
import Mathlib.Data.ZMod.Basic
namespace Peanlib.RootZModValAdd
open Peanlib.Compare
set_option maxRecDepth 4096
def pos : Int → Nat
 | .ofNat n => n
 | .negSucc _ => 0
def neg : Int → Nat
 | .ofNat _ => 0
 | .negSucc n => n+1
theorem absSplit (a : Int) : a.natAbs = pos a+neg a := by
  cases a with
  | ofNat n => exact (Nat.add_zero n).symm
  | negSucc n => exact (Nat.zero_add (n+1)).symm
theorem subCode (m n : Nat) : m + neg (Int.subNatNat m n) = n + pos (Int.subNatNat m n) := by
  unfold Int.subNatNat
  split
  · rename_i h
    change m + 0 = n + (m-n)
    rw [Nat.add_zero,Nat.add_comm n]
    exact (addSub (Nat.le_of_sub_eq_zero h)).symm.trans (Nat.add_comm n (m-n))
  · rename_i k h
    change m + k.succ = n+0
    rw [Nat.add_zero,← h]
    apply addSub
    apply Nat.le_of_lt
    exact Nat.lt_of_not_ge (fun H => Nat.noConfusion (h.symm.trans (subZero H)))
theorem addCode (a b : Int) : pos a+pos b+neg (a+b) = neg a+neg b+pos (a+b) := by
  cases a with
  | ofNat a => cases b with
    | ofNat b => exact (Nat.add_zero (a+b)).trans (Nat.zero_add (a+b)).symm
    | negSucc b =>
      change a+0+neg (Int.subNatNat a (b+1)) = 0+(b+1)+pos (Int.subNatNat a (b+1))
      rw [Nat.add_zero a,Nat.zero_add (b+1)]
      exact subCode a (b+1)
  | negSucc a => cases b with
    | ofNat b =>
      change 0+b+neg (Int.subNatNat b (a+1)) = (a+1)+0+pos (Int.subNatNat b (a+1))
      rw [Nat.zero_add b,Nat.add_zero (a+1)]
      exact subCode b (a+1)
    | negSucc b =>
      change 0+0+((a+b+1)+1) = (a+1)+(b+1)+0
      rw [Nat.zero_add,Nat.add_zero,← Nat.add_assoc (a+1) b 1,Nat.add_right_comm a 1 b]
def zzero (n:Nat) : ZMod n := Nat.casesOn n (0:Int) (fun k => (0 : Fin (k+1)))
def zadd (n:Nat) : ZMod n → ZMod n → ZMod n := Nat.casesOn n Int.add (fun _k => Fin.add)
theorem valAddLe : ∀ {n : Nat} (a b : ZMod n), (zadd n a b).val ≤ a.val+b.val := by
  intro n a b
  cases n with
  | zero =>
    change Int at a b
    change (a+b).natAbs ≤ a.natAbs+b.natAbs
    rw [absSplit (a+b),absSplit a,absSplit b]
    apply (nleIff _ _).mp
    intro deny
    apply Replay.exportedNegative
    intro rem pair
    apply pair
    intro left right
    have eqn := addCode a b
    cases h : a+b with
    | ofNat _k => exact right (pos a) (neg a) (pos b) (neg b) (pos (a+b)) (neg (a+b)) (congrArg neg h) eqn deny
    | negSucc _k => exact left (pos a) (neg a) (pos b) (neg b) (pos (a+b)) (neg (a+b)) (congrArg pos h) eqn deny
  | succ n =>
    change (a.val+b.val)%(n+1) ≤ a.val+b.val
    apply (nleIff _ _).mp
    intro deny
    apply Replay.exportedNegative
    intro rem pair
    exact rem (a.val+b.val) (n+1) ((a.val+b.val)/(n+1)) ((a.val+b.val)%(n+1)) (splitNat (Nat.succ_pos n) (a.val+b.val)).symm deny
end Peanlib.RootZModValAdd
#print axioms Peanlib.RootZModValAdd.valAddLe

#print axioms Peanlib.RootZModValAdd.absSplit
#print axioms Peanlib.RootZModValAdd.subCode
#print axioms Peanlib.RootZModValAdd.addCode
#print axioms Peanlib.Compare.splitNat
#print axioms Peanlib.RootZModValAdd.zadd
#print axioms ZMod.val
