import IntParityFourSupport
import IntIntervalSupport
import ZModMinAbsSupport
import ZModXgcdSupport
import ModeqReplay_0c884883ada34103
import ModeqReplay_cf5130c66e05c95b
import ZModXgcdReplay_458331cfd9516096
import ExtReplay_8023228f2c6e6f69
namespace Peanlib.IntModEqCompletion
open Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.IntFibRec Peanlib.IntParityFour Peanlib.ZModInt Peanlib.Compare Peanlib.ZModExtBridge

def DvdCert : Prop := (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((n4 + n3) + (0 + ((n1 * n6) + (n0 * n7)))) = ((n5 + n2) + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, ((((n4 + n3) + (0 + ((n1 * n6) + (n0 * n7)))) = ((n5 + n2) + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False)))))))
def MulCert : Prop := (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 * n6) + (n3 * n7)) + (((n5 * n8) + (n4 * n9)) + ((n1 * n10) + (n0 * n11)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n8) + (n5 * n9)) + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False)))))))))))))

theorem modEqDvdCF (D:DvdCert) (x0 x1 x2:Int) : Int.ModEq x0 x1 x2 ↔ x0 ∣ (x2-x1) :=
 (stableIffBridge (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (dvdBridge (encode x0) (rawAdd (encode x2) (rawNeg (encode x1))) (decode_encode x0) (add_correct (encode x2) (rawNeg (encode x1)) (decode_encode x2) (neg_correct (encode x1) (decode_encode x1)))) (stableModEq x0 x1 x2) (stableDvd x0 (x2-x1))).mp (D (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg)

theorem modEqAddCF (D:DvdCert) {a b n:Int} : Int.ModEq n a b ↔ ∃ t:Int,b=a+n*t := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (modEqDvdCF D n a b).mp h
    exact ⟨t,(intSubAddCF b a).symm.trans ((congrArg (fun z:Int=>z+a) ht).trans (Peanlib.SignedBits.intAddCommCF _ _))⟩
  · intro h
    obtain ⟨t,ht⟩:=h
    exact (modEqDvdCF D n a b).mpr ⟨t,(congrArg (fun z:Int=>z-a) ht).trans (signedSubSumLeftCF a (n*t))⟩

theorem modMulCF (M:MulCert) (x0 x1 x2 x3 x4:Int) : Int.ModEq x0 x1 x2 → Int.ModEq x0 x3 x4 → Int.ModEq x0 (x1*x3) (x2*x4) :=
 (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (congrImp (modEqBridge (encode x0) (encode x3) (encode x4) (decode_encode x0) (decode_encode x3) (decode_encode x4)) (modEqBridge (encode x0) (rawMul (encode x1) (encode x3)) (rawMul (encode x2) (encode x4)) (decode_encode x0) (mul_correct (encode x1) (encode x3) (decode_encode x1) (decode_encode x3)) (mul_correct (encode x2) (encode x4) (decode_encode x2) (decode_encode x4))))).mp (M (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg (encode x4).pos (encode x4).neg)

theorem modPowCF (M:MulCert) (S:Peanlib.SignedBits.NatSplitCert) {a b n:Int} (m:Nat) (h:Int.ModEq n a b) : Int.ModEq n (Int.pow a m) (Int.pow b m) := by
  induction m with
  | zero => rw [intPowZeroCF,intPowZeroCF] 
  | succ m ih =>
    rw [intPowSuccCF S,intPowSuccCF S]
    exact modMulCF M n _ _ a b ih h

theorem gcdModCF (C:XgcdStepCert) (D:DvdCert) (a b:Nat) : Int.ModEq (Int.ofNat b) (Int.ofNat a*Nat.gcdA a b) (Int.ofNat (Nat.gcd a b)) :=
  (modEqAddCF D).mpr ⟨Nat.gcdB a b,intGcdBezoutCF C a b⟩

theorem coprimeModCF (C:XgcdStepCert) (D:DvdCert) {a b:Nat} (h:Nat.gcd a b=1) : ∃ y:Int,Int.ModEq (Int.ofNat b) (Int.ofNat a*y) 1 := by
  refine ⟨Nat.gcdA a b,?_⟩
  exact (congrArg (fun z:Nat=>Int.ModEq (Int.ofNat b) (Int.ofNat a*Nat.gcdA a b) (Int.ofNat z)) h ▸ gcdModCF C D a b)

theorem representativeCF (S:Peanlib.SignedBits.NatSplitCert) (a:Int) {b:Int} (hb:0<b) : ∃ z:Nat,Int.ofNat z<b ∧ Int.ModEq b (Int.ofNat z) a := by
  cases b with
  | negSucc m => exact False.elim (by cases hb)
  | ofNat m =>
    have hm:0<m:=intNatLt.mp hb
    have hn:Int.ofNat m≠0:=fun h=>Nat.ne_of_gt hm (Int.ofNat.inj h)
    have hB:=intRemBound a (Int.ofNat m) hn
    cases he:a%Int.ofNat m with
    | negSucc k => rw [he] at hB; cases hB.1
    | ofNat r =>
      rw [he] at hB
      have hr:r<m:=intNatLt.mp hB.2
      refine ⟨r,intNatLt.mpr hr,?_⟩
      change Int.ofNat (r%m)=a%Int.ofNat m
      exact (congrArg Int.ofNat (smallModPACF S m r hr)).trans he.symm

theorem representativeIntCF (S:Peanlib.SignedBits.NatSplitCert) (a:Int) {b:Int} (hb:0<b) : ∃ z:Int,0≤z ∧ z<b ∧ Int.ModEq b z a := by
  obtain ⟨r,hr,hc⟩:=representativeCF S a hb
  exact ⟨Int.ofNat r,Int.ofNat_nonneg _,hr,hc⟩

end Peanlib.IntModEqCompletion
#print axioms Peanlib.IntModEqCompletion.modEqAddCF
#print axioms Peanlib.IntModEqCompletion.modPowCF
#print axioms Peanlib.IntModEqCompletion.gcdModCF
#print axioms Peanlib.IntModEqCompletion.coprimeModCF
#print axioms Peanlib.IntModEqCompletion.representativeIntCF
