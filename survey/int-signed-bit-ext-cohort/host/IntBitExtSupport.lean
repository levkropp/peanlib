import IntBitPointSupport
namespace Peanlib.SignedBits
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.SignedDiv

theorem ntestEventuallyZeroCF (n k:Nat) (h:n<k) : ntest n k=false := by
  induction k generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    cases n with
    | zero => exact ntestZeroAllCF _
    | succ n =>
      rw [ntestShiftSuccCF]
      exact ih _ (Nat.lt_of_lt_of_le (digitDecrease (Nat.le_refl 2) (Nat.succ_pos n)) (Nat.le_of_lt_succ h))

theorem ntestExtFuelCF (H:NatParityCert) (fuel a b:Nat) (ha:a<fuel) (hb:b<fuel)
    (h:∀ k:Nat, ntest a k=ntest b k) : a=b := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ fuel ih =>
    cases fuel with
    | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)).trans (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)).symm
    | succ fuel =>
      have qa : a/2<fuel.succ := by
        cases a with
        | zero => exact Nat.succ_pos _
        | succ a => exact Nat.lt_of_lt_of_le (digitDecrease (Nat.le_refl 2) (Nat.succ_pos a)) (Nat.le_of_lt_succ ha)
      have qb : b/2<fuel.succ := by
        cases b with
        | zero => exact Nat.succ_pos _
        | succ b => exact Nat.lt_of_lt_of_le (digitDecrease (Nat.le_refl 2) (Nat.succ_pos b)) (Nat.le_of_lt_succ hb)
      have Q := ih (a/2) (b/2) qa qb (fun k=>(ntestShiftSuccCF a k).symm.trans ((h k.succ).trans (ntestShiftSuccCF b k)))
      have R : a%2=b%2 := (ntestToNatCF H a).symm.trans ((congrArg Bool.toNat (h 0)).trans (ntestToNatCF H b))
      calc
        a = 2*(a/2)+a%2 := (splitNat (Nat.succ_pos 1) a).symm
        _ = 2*(b/2)+a%2 := congrArg (fun z=>2*z+a%2) Q
        _ = 2*(b/2)+b%2 := congrArg (fun z=>2*(b/2)+z) R
        _ = b := splitNat (Nat.succ_pos 1) b

theorem ntestExtCF (H:NatParityCert) {a b:Nat} (h:∀ k:Nat, ntest a k=ntest b k) : a=b :=
  ntestExtFuelCF H (a+b+1) a b (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (Nat.lt_succ_of_le (Nat.le_add_left _ _)) h

theorem boolNotInjCF {a b:Bool} (h:Bool.not a=Bool.not b) : a=b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (Bool.noConfusion h)

theorem itestExtCF (H:NatParityCert) {a b:Int} (h:∀ k:Nat, itest a k=itest b k) : a=b := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact congrArg Int.ofNat (ntestExtCF H h)
    | negSucc b =>
      let k:=a+b+1
      have E:=h k
      change ntest a k=Bool.not (ntest b k) at E
      rw [ntestEventuallyZeroCF a k (Nat.lt_succ_of_le (Nat.le_add_right _ _)),ntestEventuallyZeroCF b k (Nat.lt_succ_of_le (Nat.le_add_left _ _))] at E
      exact False.elim (Bool.noConfusion E)
  | negSucc a =>
    cases b with
    | ofNat b =>
      let k:=a+b+1
      have E:=h k
      change Bool.not (ntest a k)=ntest b k at E
      rw [ntestEventuallyZeroCF a k (Nat.lt_succ_of_le (Nat.le_add_right _ _)),ntestEventuallyZeroCF b k (Nat.lt_succ_of_le (Nat.le_add_left _ _))] at E
      exact False.elim (Bool.noConfusion E)
    | negSucc b => exact congrArg Int.negSucc (ntestExtCF H (fun k=>boolNotInjCF (h k)))

theorem signedTestBitZeroCF (H:NatSplitCert) (b:Bool) (a:Int) : itest (Int.bit b a) 0=b :=
  signedBoddBitCF H b a

theorem signedTestBitLnotCF (a:Int) (k:Nat) : itest (Int.lnot a) k=Bool.not (itest a k) := by
  cases a with
  | ofNat a => rfl
  | negSucc a =>
    change ntest a k=Bool.not (Bool.not (ntest a k))
    cases ntest a k <;> rfl

theorem signedTestBitLnotArithmeticCF (H:NatParityCert) (a:Int) (k:Nat) : itest (Int.lnot a) k=Bool.not (itest a k) := by
  cases a with
  | ofNat a => rfl
  | negSucc a =>
    change ntest a k=Bool.not (Bool.not (ntest a k))
    apply boolFromNatCF
    have E : (ntest a k).toNat = (a >>> k)%2 := ntestToNatCF H (a >>> k)
    have F : (Bool.not (Bool.not (ntest a k))).toNat = (a >>> k)%2 := by
      cases hb:ntest a k
      · rw [hb] at E; exact E
      · rw [hb] at E; exact E
    exact E.trans F.symm

theorem cleanOrPointwiseEqCF (H:NatSplitCert) (P:NatParityCert) (a b:Int) : cleanIBitwise or a b=cleanILor a b := by
  apply itestExtCF P
  intro k
  rw [signedPointwiseCF H,signedLorPointCF H]
theorem cleanAndPointwiseEqCF (H:NatSplitCert) (P:NatParityCert) (a b:Int) : cleanIBitwise and a b=cleanILand a b := by
  apply itestExtCF P
  intro k
  rw [signedPointwiseCF H,signedLandPointCF H]
theorem cleanDiffPointwiseEqCF (H:NatSplitCert) (P:NatParityCert) (a b:Int) : cleanIBitwise (fun x y=>x&&!y) a b=cleanILdiff a b := by
  apply itestExtCF P
  intro k
  rw [signedPointwiseCF H,signedLdiffPointCF H]
theorem cleanXorPointwiseEqCF (H:NatSplitCert) (P:NatParityCert) (a b:Int) : cleanIBitwise xor a b=cleanIXor a b := by
  apply itestExtCF P
  intro k
  rw [signedPointwiseCF H,signedXorPointCF H]
end Peanlib.SignedBits
#print axioms Peanlib.SignedBits.ntestEventuallyZeroCF
#print axioms Peanlib.SignedBits.ntestExtFuelCF
#print axioms Peanlib.SignedBits.ntestExtCF
#print axioms Peanlib.SignedBits.boolNotInjCF
#print axioms Peanlib.SignedBits.itestExtCF
#print axioms Peanlib.SignedBits.signedTestBitZeroCF
#print axioms Peanlib.SignedBits.signedTestBitLnotCF

#print axioms Peanlib.SignedBits.signedTestBitLnotArithmeticCF
#print axioms Peanlib.SignedBits.cleanOrPointwiseEqCF
#print axioms Peanlib.SignedBits.cleanAndPointwiseEqCF
#print axioms Peanlib.SignedBits.cleanDiffPointwiseEqCF
#print axioms Peanlib.SignedBits.cleanXorPointwiseEqCF
