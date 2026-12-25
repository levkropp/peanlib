namespace Peanlib.BitwiseView
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.BitView

def digitOut (f : Bool→Bool→Bool) (n m : Nat) : Nat :=
  if n=0 then (f false true).toNat*(m%2) else if m=0 then (f true false).toNat*(n%2)
  else (f (digit n) (digit m)).toNat

theorem digitOutLeft (f : Bool→Bool→Bool) (m : Nat) : digitOut f 0 m=(f false true).toNat*(m%2) := rfl

theorem digitOutRight (f : Bool→Bool→Bool) (n : Nat) : digitOut f n 0=(f true false).toNat*(n%2) := by
  cases n with
  | zero => change (f false true).toNat*0=(f true false).toNat*0;rw [Nat.mul_zero,Nat.mul_zero]
  | succ n => rfl

theorem digitOutStep (f : Bool→Bool→Bool) (n m : Nat) (hn : n≠0) (hm : m≠0) : digitOut f n m=(f (digit n) (digit m)).toNat := by
  unfold digitOut; rw [if_neg hn,if_neg hm]

theorem bwModTwo (f : Bool→Bool→Bool) (n m : Nat) : cleanNatBitwise f n m%2=digitOut f n m := by
  by_cases hn : n=0
  · rw [hn,bwLeftZero,digitOutLeft]
    cases f false true
    · exact (Nat.zero_mul _).symm
    · exact (Nat.one_mul _).symm
  · by_cases hm : m=0
    · rw [hm,bwRightZero,digitOutRight]
      cases f true false
      · exact (Nat.zero_mul _).symm
      · exact (Nat.one_mul _).symm
    · rw [bwStep f n m hn hm,digitOutStep f n m hn hm]
      let r := (f (digit n) (digit m)).toNat
      let q := cleanNatBitwise f (n/2) (m/2)
      have rb : r<2 := Nat.succ_le_succ (codeBound _)
      exact (Peanlib.Compare.splitUnique rb (Nat.mod_lt (2*q+r) (Nat.succ_pos 1)) (Peanlib.Compare.splitNat (Nat.succ_pos 1) (2*q+r)).symm).2.symm

theorem bwDivTwo (f : Bool→Bool→Bool) (n m : Nat) (hn : n≠0) (hm : m≠0) : cleanNatBitwise f n m/2=cleanNatBitwise f (n/2) (m/2) := by
  rw [bwStep f n m hn hm]
  let r := (f (digit n) (digit m)).toNat
  let q := cleanNatBitwise f (n/2) (m/2)
  have rb : r<2 := Nat.succ_le_succ (codeBound _)
  exact (Peanlib.Compare.splitUnique rb (Nat.mod_lt (2*q+r) (Nat.succ_pos 1)) (Peanlib.Compare.splitNat (Nat.succ_pos 1) (2*q+r)).symm).1.symm

theorem shiftQuot (n k : Nat) : n/Nat.pow 2 k.succ=(n/2)/Nat.pow 2 k := by
  change n/(Nat.pow 2 k*2)=(n/2)/Nat.pow 2 k
  rw [Nat.mul_comm (Nat.pow 2 k) 2]
  exact (divDivPositive n 2 (Nat.pow 2 k) (Nat.succ_pos 1) (Nat.pow_pos (Nat.succ_pos 1))).symm

theorem zeroQuot (k : Nat) : 0/Nat.pow 2 k=0 := by
  let p := Nat.pow 2 k
  have hp : 0<p := Nat.pow_pos (Nat.succ_pos 1)
  have E : p*0+0=0 := rfl
  exact (Peanlib.Compare.splitUnique hp (Nat.mod_lt 0 hp) (E.trans (Peanlib.Compare.splitNat hp 0).symm)).1.symm

theorem bwDigits (f : Bool→Bool→Bool) (n m k : Nat) :
    (cleanNatBitwise f n m/Nat.pow 2 k)%2=digitOut f (n/Nat.pow 2 k) (m/Nat.pow 2 k) := by
  induction k generalizing n m with
  | zero =>
    change (cleanNatBitwise f n m/1)%2=digitOut f (n/1) (m/1)
    rw [divOneClean,divOneClean,divOneClean]
    exact bwModTwo f n m
  | succ k ih =>
    by_cases hn : n=0
    · rw [hn,bwLeftZero,zeroQuot,digitOutLeft]
      cases f false true
      · change (0/Nat.pow 2 k.succ)%2=0*(m/Nat.pow 2 k.succ%2);rw [zeroQuot]; exact (Nat.zero_mul _).symm
      · exact (Nat.one_mul _).symm
    · by_cases hm : m=0
      · rw [hm,bwRightZero,zeroQuot,digitOutRight]
        cases f true false
        · change (0/Nat.pow 2 k.succ)%2=0*(n/Nat.pow 2 k.succ%2);rw [zeroQuot]; exact (Nat.zero_mul _).symm
        · exact (Nat.one_mul _).symm
      · rw [shiftQuot, bwDivTwo f n m hn hm,shiftQuot,shiftQuot]
        exact ih (n/2) (m/2)
end Peanlib.BitwiseView
#print axioms Peanlib.BitwiseView.digitOutRight
#print axioms Peanlib.BitwiseView.bwModTwo
#print axioms Peanlib.BitwiseView.bwDivTwo
#print axioms Peanlib.BitwiseView.bwDigits
