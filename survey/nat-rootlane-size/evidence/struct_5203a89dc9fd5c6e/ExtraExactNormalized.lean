import GraphBridge
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
open Peanlib.Compare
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

abbrev NatPS := PSigma (fun _ : Nat => Nat)

def bitPairMeasure (p : NatPS) : Nat := PSigma.casesOn p (fun n _=>n)

def cleanBitwiseStep (f : Bool→Bool→Bool) (p : NatPS)
    (rec : (q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p : NatPS => ((q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat)→Nat) p
    (fun n m r =>
      if h : n=0 then
        if _h' : f false true=true then m else 0
      else if _h' : m=0 then
        if _h'' : f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h))
        if _h'' : f (decide b1) (decide b2)=true then val+val+1 else val+val) rec

def cleanNatBitwise (f : Bool→Bool→Bool) (n m : Nat) : Nat :=
  WellFounded.Nat.fix bitPairMeasure (cleanBitwiseStep f) ⟨n,m⟩

def cleanLand (n m : Nat) : Nat := cleanNatBitwise and n m

end Peanlib.ScopeListSum

namespace Peanlib.BitView
open Peanlib.Compare
theorem codeBound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
theorem codeEq (a b : Bool) : (a = b) ↔ (a.toNat = b.toNat) := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h
theorem codeNot (b : Bool) : (!b).toNat = 1-b.toNat := by cases b <;> rfl
theorem codeAnd (a b : Bool) : (a && b).toNat = a.toNat*b.toNat := by cases a <;> cases b <;> rfl
theorem codeOr (a b : Bool) : (a || b).toNat = max a.toNat b.toNat := by cases a <;> cases b <;> rfl
theorem codeXor (a b : Bool) : (Bool.xor a b).toNat = (a.toNat+b.toNat)%2 := by cases a <;> cases b <;> rfl
theorem codeBit (b : Bool) (n : Nat) : Nat.bit b n = 2*n+b.toNat := by cases b <;> rfl
theorem codeDiv2 (n : Nat) : Nat.div2 n = n/2 := rfl

theorem shiftLeftPow (n k : Nat) : n <<< k = n * Nat.pow 2 k := by
  induction k generalizing n with
  | zero => exact (Nat.mul_one n).symm
  | succ k ih =>
    change (2*n) <<< k = n * (Nat.pow 2 k * 2)
    rw [ih]
    rw [Nat.mul_comm 2 n,mulAssoc n 2 (Nat.pow 2 k),Nat.mul_comm 2 (Nat.pow 2 k)]

theorem divDivPositive (n a b : Nat) (ha : 0<a) (hb : 0<b) :
    (n/a)/b = n/(a*b) := by
  let q := n/a/b
  let r := a*((n/a)%b)+n%a
  have rb : r < a*b := by
    unfold r
    have h := Nat.add_lt_add_left (Nat.mod_lt n ha) (a*((n/a)%b))
    have h' : a*((n/a)%b)+a ≤ a*b := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left a (Nat.mod_lt (n/a) hb)
    exact Nat.lt_of_lt_of_le h h'
  have E : (a*b)*q+r=n := calc
    (a*b)*q+r = a*(b*q+(n/a)%b)+n%a := by
      unfold q r
      rw [Nat.mul_add,mulAssoc,Nat.add_assoc]
    _ = a*(n/a)+n%a := congrArg (fun t=>a*t+n%a) (splitNat hb (n/a))
    _ = n := splitNat ha n
  have hpos : 0<a*b := Nat.mul_pos ha hb
  exact (splitUnique rb (Nat.mod_lt n hpos) (E.trans (splitNat hpos n).symm)).1

theorem divOneClean (n : Nat) : n/1=n := by
  have h := splitNat (Nat.succ_pos 0) n
  have mr : n%1=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos 0)))
  rw [Nat.one_mul,mr,Nat.add_zero] at h
  exact h

theorem shiftRightPow (n k : Nat) : n >>> k = n / Nat.pow 2 k := by
  induction k with
  | zero => exact (divOneClean n).symm
  | succ k ih =>
    change (n >>> k)/2 = n / (Nat.pow 2 k * 2)
    rw [ih]
    exact divDivPositive n (Nat.pow 2 k) 2 (Nat.pow_pos (by decide)) (by decide)

theorem cleanLandGoOneCode (a fuel:Nat) (h:Peanlib.ScopeListSum.bitPairMeasure ⟨1,a⟩<fuel) :
    WellFounded.Nat.fix.go Peanlib.ScopeListSum.bitPairMeasure (Peanlib.ScopeListSum.cleanBitwiseStep and) fuel ⟨1,a⟩ h =
    if a%2=1 then 1 else 0 := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel =>
    cases fuel with
    | zero => exact False.elim (Nat.lt_irrefl 1 h)
    | succ fuel =>
      cases a with
      | zero => rfl
      | succ a =>
        change (if decide ((a+1)%2=1)=true then 1 else 0)=if (a+1)%2=1 then 1 else 0
        by_cases e : (a+1)%2=1
        · rw [if_pos e,decide_eq_true e];rfl
        · rw [if_neg e,decide_eq_false e];rfl

theorem cleanLandOneCode (a:Nat) : Peanlib.ScopeListSum.cleanLand 1 a=if a%2=1 then 1 else 0 := by
  unfold Peanlib.ScopeListSum.cleanLand Peanlib.ScopeListSum.cleanNatBitwise WellFounded.Nat.fix
  exact cleanLandGoOneCode a _ _

def cleanTestBit (n i : Nat) : Bool := Peanlib.ScopeListSum.cleanLand 1 (n>>>i) != 0
def cleanBodd (n : Nat) : Bool := cleanTestBit n 0

theorem parityCases (n : Nat) : n%2=0 ∨ n%2=1 := by
  have h := Nat.mod_lt n (by decide : 0<2)
  cases e : n%2 with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k =>
      have bad : k.succ.succ < 2 := by simpa only [e] using h
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) bad)

theorem codeTestBit (n i : Nat) : (cleanTestBit n i).toNat = (n/Nat.pow 2 i)%2 := by
  unfold cleanTestBit
  rw [cleanLandOneCode,shiftRightPow]
  cases parityCases (n/Nat.pow 2 i) with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

theorem codeBodd (n : Nat) : (cleanBodd n).toNat = n%2 := by
  unfold cleanBodd
  rw [codeTestBit]
  change (n/1)%2=n%2
  rw [divOneClean]

theorem fillFalse (n k : Nat) : Nat.shiftLeft' false n k = n * Nat.pow 2 k := by
  induction k with
  | zero => exact (Nat.mul_one n).symm
  | succ k ih =>
    change Nat.bit false (Nat.shiftLeft' false n k) = n * (Nat.pow 2 k * 2)
    rw [codeBit,ih]
    change 2 * (n*Nat.pow 2 k) + 0 = n*(Nat.pow 2 k*2)
    rw [Nat.add_zero,Nat.mul_comm 2,mulAssoc]

theorem fillTrue (n k : Nat) : Nat.shiftLeft' true n k + 1 = (n+1)*Nat.pow 2 k := by
  induction k with
  | zero => exact (Nat.mul_one (n+1)).symm
  | succ k ih =>
    change Nat.bit true (Nat.shiftLeft' true n k) + 1 = (n+1)*(Nat.pow 2 k*2)
    rw [codeBit]
    change 2 * Nat.shiftLeft' true n k + 1 + 1 = (n+1)*(Nat.pow 2 k*2)
    rw [Nat.add_assoc]
    change 2 * Nat.shiftLeft' true n k + 2 = (n+1)*(Nat.pow 2 k*2)
    rw [← Nat.mul_succ]
    change 2 * (Nat.shiftLeft' true n k+1) = (n+1)*(Nat.pow 2 k*2)
    rw [ih,Nat.mul_comm 2,mulAssoc]

theorem codeFill (b : Bool) (n k : Nat) : Nat.shiftLeft' b n k = (n+b.toNat)*Nat.pow 2 k-b.toNat := by
  cases b with
  | false =>
    change Nat.shiftLeft' false n k=(n+0)*Nat.pow 2 k-0
    rw [Nat.add_zero,Nat.sub_zero,fillFalse]
  | true =>
    change Nat.shiftLeft' true n k=(n+1)*Nat.pow 2 k-1
    exact readSub ((Nat.add_comm 1 _).trans (fillTrue n k))

theorem codeShiftRight (n k : Nat) : Nat.shiftRight n k = n / Nat.pow 2 k := shiftRightPow n k
theorem codeShiftLeft (n k : Nat) : Nat.shiftLeft n k = n * Nat.pow 2 k := shiftLeftPow n k
end Peanlib.BitView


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

namespace Peanlib.StructuralExtra
theorem exact : ∀ {_x0 : Bool} {_x1 : Nat} {_x2 : Nat} (_x3 : (¬ ((Nat.shiftLeft' _x0 _x1 _x2) = (0:Nat)))), ((Peanlib.BitView.cleanSize (Nat.shiftLeft' _x0 _x1 _x2)) = ((Peanlib.BitView.cleanSize _x1) + _x2)) := by
  intro x0 x1 x2 x3
  have certificate := Peanlib.Structural.original x0.toNat x1 x2 ( (Peanlib.BitView.codeBound x0) ) (fun h0 => ( x3 ) (by
      repeat
        first
        | rewrite [Peanlib.BitView.codeFill]
      exact ( h0 )))
  exact (by
    repeat
      first
      | rewrite [Peanlib.BitView.codeSize]
      | rewrite [Peanlib.BitView.codeFill]
    exact ( certificate ))
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
