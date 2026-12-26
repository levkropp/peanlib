import FinsetRangeGroup
import IntSemantic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
open Peanlib.FinBigOps Peanlib.FinNatRangeFold Peanlib.FinsetRangeLaws Peanlib.SignedEncoding
namespace Peanlib.SignedIntervalFold
universe u
set_option maxHeartbeats 0

theorem codeAddAssocCF (a b c:Code):rawAdd (rawAdd a b) c=rawAdd a (rawAdd b c) := by
  cases a with | mk ap an =>
    cases b with | mk bp bn =>
      cases c with | mk cp cn =>
        change Code.mk ((ap+bp)+cp) ((an+bn)+cn)=Code.mk (ap+(bp+cp)) (an+(bn+cn))
        exact (congrArg (fun x=>Code.mk x ((an+bn)+cn)) (Nat.add_assoc ap bp cp)).trans (congrArg (Code.mk (ap+(bp+cp))) (Nat.add_assoc an bn cn))
theorem codeAddCommCF (a b:Code):rawAdd a b=rawAdd b a := by
  cases a with | mk ap an =>
    cases b with | mk bp bn =>
      change Code.mk (ap+bp) (an+bn)=Code.mk (bp+ap) (bn+an)
      exact (congrArg (fun x=>Code.mk x (an+bn)) (Nat.add_comm ap bp)).trans (congrArg (Code.mk (bp+ap)) (Nat.add_comm an bn))
theorem intAddAssocCF (a b c:Int):(a+b)+c=a+(b+c) := by
  let A:=encode a;let B:=encode b;let C:=encode c
  have l:=add_correct (rawAdd A B) C (add_correct A B (decode_encode a) (decode_encode b)) (decode_encode c)
  have r:=add_correct A (rawAdd B C) (decode_encode a) (add_correct B C (decode_encode b) (decode_encode c))
  exact l.symm.trans ((congrArg decode (codeAddAssocCF A B C)).trans r)
theorem intAddCommCF (a b:Int):a+b=b+a := by
  let A:=encode a;let B:=encode b
  exact (add_correct A B (decode_encode a) (decode_encode b)).symm.trans ((congrArg decode (codeAddCommCF A B)).trans (add_correct B A (decode_encode b) (decode_encode a)))
theorem intAddZeroCF (a:Int):a+0=a := by
  cases a with
  | ofNat n=>rfl
  | negSucc n=>exact Peanis.Analysis.Difference.neg n

theorem intNegAddCF (a b:Int):-(a+b)=(-a)+(-b) := by
  let A:=encode a;let B:=encode b
  have l:=neg_correct (rawAdd A B) (add_correct A B (decode_encode a) (decode_encode b))
  have r:=add_correct (rawNeg A) (rawNeg B) (neg_correct A (decode_encode a)) (neg_correct B (decode_encode b))
  exact l.symm.trans (rfl.trans r)
theorem intAddNegCF (a:Int):a+(-a)=0 := by
  let A:=encode a
  have h:Eqv (rawAdd A (rawNeg A)) (natCode 0) := by
    change (A.pos+A.neg)+0=(A.neg+A.pos)+0
    rw [Nat.add_zero,Nat.add_zero,Nat.add_comm]
  exact (add_correct A (rawNeg A) (decode_encode a) (neg_correct A (decode_encode a))).symm.trans (((eqv_iff _ _).mp h).trans (natCode_correct 0))
theorem intSubEqCF (a b:Int):a-b=a+(-b) := rfl
theorem intSubAddCancelCF (a b:Int):(a-b)+b=a := by
  rw [intSubEqCF,intAddAssocCF,intAddCommCF (-b) b,intAddNegCF,intAddZeroCF]
theorem intAddSubCancelCF (a b:Int):(a+b)-b=a := by
  rw [intSubEqCF,intAddAssocCF,intAddNegCF,intAddZeroCF]
theorem intSubAddCF (a b c:Int):a+c-b=(a-b)+c := by
  rw [intSubEqCF,intSubEqCF,intAddAssocCF,intAddAssocCF,intAddCommCF c (-b)]
theorem intSubDecCF (a b:Int):a-(b-1)=(a-b)+1 := by
  rw [intSubEqCF b 1,intSubEqCF a (b+(-1)),intNegAddCF]
  change a+((-b)+1)=(a-b)+1
  exact (intAddAssocCF _ _ _).symm

theorem intNonnegToNatCF {z:Int}(h:0≤z):(Int.ofNat z.toNat)=z := by
  cases z with
  | ofNat n=>rfl
  | negSucc n=>change (Int.negSucc n).NonNeg at h;cases h

theorem nonnegDiffCF {a b:Int}(h:a≤b):0≤b-a := by
  change ((b-a)+0).NonNeg
  rw [intAddZeroCF]
  exact h

theorem lenPlusOneCF {z:Int}(h:0≤z): (z+1).toNat=z.toNat+1 := by
  have e:=intNonnegToNatCF h
  rw [← e]
  rfl

theorem intIntervalLenSucc {a b:Int}(h:a≤b): (b+1-a).toNat=(b-a).toNat+1 := by
  rw [intSubAddCF]
  exact lenPlusOneCF (nonnegDiffCF h)

theorem intervalEndpoint {a b:Int}(h:a≤b): a+Int.ofNat (b-a).toNat=b := by
  rw [intNonnegToNatCF (nonnegDiffCF h),intAddCommCF a (b-a)]
  exact intSubAddCancelCF b a

def intInterval (a:Int)(n:Nat) : List Int := (List.range n).map (fun k=>a+Int.ofNat k)
def prodIccCF {M:Type u}[CommMonoid M](f:Int→M)(a b:Int) : M := ((intInterval a (b+1-a).toNat).map f).foldr (·*·) 1
def prodIcoCF {M:Type u}[CommMonoid M](f:Int→M)(a b:Int) : M := ((intInterval a (b-a).toNat).map f).foldr (·*·) 1
def sumIccCF {M:Type u}[AddCommMonoid M](f:Int→M)(a b:Int) : M := ((intInterval a (b+1-a).toNat).map f).foldr (·+·) 0
def sumIcoCF {M:Type u}[AddCommMonoid M](f:Int→M)(a b:Int) : M := ((intInterval a (b-a).toNat).map f).foldr (·+·) 0

theorem mapIntRangeCF {M:Type u}(f:Int→M)(a:Int)(l:List Nat): (l.map (fun k=>a+Int.ofNat k)).map f=l.map (fun k=>f (a+Int.ofNat k)) := by
  induction l with
  | nil=>rfl
  | cons k l ih=>exact congrArg (f (a+Int.ofNat k)::·) ih

theorem prodIccRangeCF {M:Type u}[CommMonoid M](f:Int→M)(a b:Int):prodIccCF f a b=prodRangeCF (fun k=>f (a+Int.ofNat k)) (b+1-a).toNat := congrArg (fun l:List M=>l.foldr (·*·) 1) (mapIntRangeCF f a _)
theorem prodIcoRangeCF {M:Type u}[CommMonoid M](f:Int→M)(a b:Int):prodIcoCF f a b=prodRangeCF (fun k=>f (a+Int.ofNat k)) (b-a).toNat := congrArg (fun l:List M=>l.foldr (·*·) 1) (mapIntRangeCF f a _)
theorem sumIccRangeCF {M:Type u}[AddCommMonoid M](f:Int→M)(a b:Int):sumIccCF f a b=sumRangeCF (fun k=>f (a+Int.ofNat k)) (b+1-a).toNat := congrArg (fun l:List M=>l.foldr (·+·) 0) (mapIntRangeCF f a _)
theorem sumIcoRangeCF {M:Type u}[AddCommMonoid M](f:Int→M)(a b:Int):sumIcoCF f a b=sumRangeCF (fun k=>f (a+Int.ofNat k)) (b-a).toNat := congrArg (fun l:List M=>l.foldr (·+·) 0) (mapIntRangeCF f a _)

theorem exact_prod_Icc_eq_prod_Ico_mul {M:Type u}[CommMonoid M](f:Int→M){l u:Int}(h:l≤u):prodIccCF f l u=prodIcoCF f l u*f u := by
  rw [prodIccRangeCF,prodIcoRangeCF,intIntervalLenSucc h,exact_prod_range_succ,intervalEndpoint h]
theorem exact_sum_Icc_eq_sum_Ico_add {M:Type u}[AddCommMonoid M](f:Int→M){l u:Int}(h:l≤u):sumIccCF f l u=sumIcoCF f l u+f u := by
  rw [sumIccRangeCF,sumIcoRangeCF,intIntervalLenSucc h,exact_sum_range_succ,intervalEndpoint h]

theorem nonnegPlusOneCF {z:Int}(h:0≤z):(z+1).NonNeg := by
  rw [← intNonnegToNatCF h]
  change (Int.ofNat (z.toNat+1)).NonNeg
  exact Int.NonNeg.mk _
theorem rightBoundCF {a b:Int}(h:a≤b):a≤b+1 := by
  change (b+1-a).NonNeg
  rw [intSubAddCF]
  exact nonnegPlusOneCF (nonnegDiffCF h)
theorem leftBoundCF {a b:Int}(h:a≤b):a-1≤b := by
  change (b-(a-1)).NonNeg
  rw [intSubDecCF]
  exact nonnegPlusOneCF (nonnegDiffCF h)
theorem leftLenCF {a b:Int}(h:a≤b): (b+1-(a-1)).toNat=(b+1-a).toNat+1 := by
  rw [intSubDecCF]
  exact lenPlusOneCF (nonnegDiffCF (rightBoundCF h))
theorem leftShiftCF (a:Int)(k:Nat):(a-1)+Int.ofNat (k+1)=a+Int.ofNat k := by
  change (a-1)+(Int.ofNat k+1)=a+Int.ofNat k
  rw [intAddCommCF (Int.ofNat k) 1,←intAddAssocCF,intSubAddCancelCF]

theorem prodRangeCongrCF {M:Type u}[CommMonoid M](n:Nat)(f g:Nat→M)(h:∀ i<n,f i=g i):prodRangeCF f n=prodRangeCF g n :=
  (exact_prod_range f).trans ((prodCongr (fun i:Fin n=>f i.val) (fun i:Fin n=>g i.val) (fun i=>h i.val i.isLt)).trans (exact_prod_range g).symm)
theorem sumRangeCongrCF {M:Type u}[AddCommMonoid M](n:Nat)(f g:Nat→M)(h:∀ i<n,f i=g i):sumRangeCF f n=sumRangeCF g n :=
  (exact_sum_range f).trans ((sumCongr (fun i:Fin n=>f i.val) (fun i:Fin n=>g i.val) (fun i=>h i.val i.isLt)).trans (exact_sum_range g).symm)

theorem prodExtendLeftCF {M:Type u}[CommMonoid M](f:Int→M){a b:Int}(h:a≤b):prodIccCF f (a-1) b=f (a-1)*prodIccCF f a b := by
  rw [prodIccRangeCF,prodIccRangeCF,leftLenCF h,exact_prod_range_succ']
  have e:=prodRangeCongrCF (b+1-a).toNat (fun k=>f ((a-1)+Int.ofNat (k+1))) (fun k=>f (a+Int.ofNat k)) (fun k _=>congrArg f (leftShiftCF a k))
  exact (congr2 (·*·) e (congrArg f (intAddZeroCF (a-1)))).trans (mul_comm _ _)
theorem sumExtendLeftCF {M:Type u}[AddCommMonoid M](f:Int→M){a b:Int}(h:a≤b):sumIccCF f (a-1) b=f (a-1)+sumIccCF f a b := by
  rw [sumIccRangeCF,sumIccRangeCF,leftLenCF h,exact_sum_range_succ']
  have e:=sumRangeCongrCF (b+1-a).toNat (fun k=>f ((a-1)+Int.ofNat (k+1))) (fun k=>f (a+Int.ofNat k)) (fun k _=>congrArg f (leftShiftCF a k))
  exact (congr2 (·+·) e (congrArg f (intAddZeroCF (a-1)))).trans (add_comm _ _)
theorem prodExtendRightCF {M:Type u}[CommMonoid M](f:Int→M){a b:Int}(h:a≤b):prodIccCF f a (b+1)=prodIccCF f a b*f (b+1) :=
  exact_prod_Icc_eq_prod_Ico_mul f (rightBoundCF h)
theorem sumExtendRightCF {M:Type u}[AddCommMonoid M](f:Int→M){a b:Int}(h:a≤b):sumIccCF f a (b+1)=sumIccCF f a b+f (b+1) :=
  exact_sum_Icc_eq_sum_Ico_add f (rightBoundCF h)

theorem negStepCF (n:Nat):-(Int.ofNat (n+1))=-(Int.ofNat n)-1 := by cases n <;> rfl
theorem symBoundCF (n:Nat): -(Int.ofNat n)≤Int.ofNat n := by
  have h : Le (rawNeg (natCode n)) (natCode n) := Nat.zero_le _
  have p:=(le_iff _ _).mp h
  rw [neg_correct (natCode n) (natCode_correct n),natCode_correct] at p
  exact p

theorem exact_prod_Icc_succ_eq_mul_endpoints {M:Type u}[CommGroup M](f:Int→M){N:Nat} :
    prodIccCF f (-(Int.ofNat (N+1))) (Int.ofNat (N+1)) = f (Int.ofNat (N+1))*f (-(Int.ofNat (N+1)))*prodIccCF f (-(Int.ofNat N)) (Int.ofNat N) := by
  rw [negStepCF]
  change prodIccCF f (-(Int.ofNat N)-1) (Int.ofNat N+1)=f (Int.ofNat N+1)*f (-(Int.ofNat N)-1)*prodIccCF f (-(Int.ofNat N)) (Int.ofNat N)
  rw [prodExtendRightCF f (leftBoundCF (symBoundCF N)),prodExtendLeftCF f (symBoundCF N)]
  exact (mul_comm _ _).trans (mul_assoc _ _ _).symm

theorem exact_sum_Icc_succ_eq_add_endpoints {M:Type u}[AddCommGroup M](f:Int→M){N:Nat} :
    sumIccCF f (-(Int.ofNat (N+1))) (Int.ofNat (N+1)) = f (Int.ofNat (N+1))+f (-(Int.ofNat (N+1)))+sumIccCF f (-(Int.ofNat N)) (Int.ofNat N) := by
  rw [negStepCF]
  change sumIccCF f (-(Int.ofNat N)-1) (Int.ofNat N+1)=f (Int.ofNat N+1)+f (-(Int.ofNat N)-1)+sumIccCF f (-(Int.ofNat N)) (Int.ofNat N)
  rw [sumExtendRightCF f (leftBoundCF (symBoundCF N)),sumExtendLeftCF f (symBoundCF N)]
  exact (add_comm _ _).trans (add_assoc _ _ _).symm
end Peanlib.SignedIntervalFold
#print axioms Peanlib.SignedIntervalFold.exact_prod_Icc_eq_prod_Ico_mul
#print axioms Peanlib.SignedIntervalFold.exact_sum_Icc_eq_sum_Ico_add
#print axioms Peanlib.SignedIntervalFold.intAddAssocCF
#print axioms Peanlib.SignedIntervalFold.intAddCommCF

#print axioms Peanlib.SignedIntervalFold.intAddNegCF
#print axioms Peanlib.SignedIntervalFold.intNegAddCF
#print axioms Peanlib.SignedIntervalFold.intIntervalLenSucc
#print axioms Peanlib.SignedIntervalFold.intervalEndpoint

#print axioms Peanlib.SignedIntervalFold.exact_prod_Icc_succ_eq_mul_endpoints
#print axioms Peanlib.SignedIntervalFold.exact_sum_Icc_succ_eq_add_endpoints
