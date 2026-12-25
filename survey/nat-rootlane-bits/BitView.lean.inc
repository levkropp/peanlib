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

