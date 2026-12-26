import SignedIntervalFold
open Peanlib.FinsetRangeLaws Peanlib.FinsetRangeGroup Peanlib.SignedIntervalFold
namespace Peanlib.SignedIntervalGroupFold
universe u
set_option maxHeartbeats 0
local instance (priority:=10000) cleanDiv (G:Type u)[CommGroup G] : Div G := (divInvCF (G:=G)).toDiv
local instance (priority:=10000) cleanInv (G:Type u)[CommGroup G] : Inv G := (divInvCF (G:=G)).toInv
local instance (priority:=10000) cleanOne (G:Type u)[CommGroup G] : One G := (divInvCF (G:=G)).toMonoid.toMulOneClass.toOne
local instance (priority:=10000) cleanMul (G:Type u)[CommGroup G] : Mul G := (divInvCF (G:=G)).toMonoid.toMulOneClass.toMul
local instance (priority:=10000) cleanSub (G:Type u)[AddCommGroup G] : Sub G := (subNegCF (G:=G)).toSub
local instance (priority:=10000) cleanNeg (G:Type u)[AddCommGroup G] : Neg G := (subNegCF (G:=G)).toNeg
local instance (priority:=10000) cleanZero (G:Type u)[AddCommGroup G] : Zero G := (subNegCF (G:=G)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanAdd (G:Type u)[AddCommGroup G] : Add G := (subNegCF (G:=G)).toAddMonoid.toAddZeroClass.toAdd

theorem intNextCF (a:Int)(k:Nat): Int.add (Int.add a (Int.ofNat k)) (Int.ofNat 1)=Int.add a (Int.ofNat (k+1)) := intAddAssocCF _ _ _

section Mul
variable {G:Type u}[CommGroup G]
theorem exact_prod_Ico_int_div (b:Nat){M:Type u}[CommGroup M](f:Int→M) :
    prodIcoCF (fun n=>f n/f (Int.add n (Int.ofNat 1))) (Int.neg (Int.ofNat b)) (Int.ofNat b)=f (Int.neg (Int.ofNat b))/f (Int.ofNat b) := by
  let a:=Int.neg (Int.ofNat b)
  let L:=(Int.sub (Int.ofNat b) a).toNat
  let g:=fun k:Nat=>f (Int.add a (Int.ofNat k))
  have q:∀ k<L,f (Int.add a (Int.ofNat k))/f (Int.add (Int.add a (Int.ofNat k)) (Int.ofNat 1))=g k/g (k+1):=fun k _=>congrArg (fun z=>f (Int.add a (Int.ofNat k))/f z) (intNextCF a k)
  rw [prodIcoRangeCF]
  change prodRangeCF (fun k=>f (Int.add a (Int.ofNat k))/f (Int.add (Int.add a (Int.ofNat k)) (Int.ofNat 1))) L=f a/f (Int.ofNat b)
  rw [Peanlib.SignedIntervalFold.prodRangeCongrCF L _ _ q,exact_prod_range_div' g L]
  unfold g L
  have h0 : Int.add a (Int.ofNat 0)=a := intAddZeroCF a
  have hL : Int.add a (Int.ofNat (Int.sub (Int.ofNat b) a).toNat)=Int.ofNat b := intervalEndpoint (symBoundCF b)
  exact (congrArg (fun x=>f x/f (Int.add a (Int.ofNat (Int.sub (Int.ofNat b) a).toNat))) h0).trans (congrArg (fun x=>f a/f x) hL)

theorem evenProdStepCF (x s a:G):x*x*((s*s)/a)=((s*x)*(s*x))/a := by
  rw [divEqCF (s*s) a,divEqCF ((s*x)*(s*x)) a]
  calc
    _=((x*x)*(s*s))*a⁻¹:=(mul_assoc _ _ _).symm
    _=((x*s)*(x*s))*a⁻¹:=congrArg (·*a⁻¹) (mulSwapMiddleCF x x s s)
    _=_:=congrArg (fun k=>(k*k)*a⁻¹) (mul_comm x s)

theorem exact_prod_Icc_of_even_eq_range {f:Int→G}(hf:∀ z:Int,f (Int.neg z)=f z)(N:Nat):
    prodIccCF f (Int.neg (Int.ofNat N)) (Int.ofNat N) = (prodRangeCF (fun k=>f (Int.ofNat k)) (N+1))^2 / f (Int.ofNat 0) := by
  induction N with
  | zero=>
    change f (Int.ofNat 0)*1=(prodRangeCF (fun k=>f (Int.ofNat k)) 1)^2/f (Int.ofNat 0)
    rw [exact_prod_range_one,pow_two]
    exact (mul_one _).trans (divMulCancelCF _ _).symm
  | succ N ih=>
    have endpoints : prodIccCF f (Int.neg (Int.ofNat (N+1))) (Int.ofNat (N+1)) = f (Int.ofNat (N+1))*f (Int.neg (Int.ofNat (N+1)))*prodIccCF f (Int.neg (Int.ofNat N)) (Int.ofNat N) := exact_prod_Icc_succ_eq_mul_endpoints (N:=N) f
    rw [endpoints,hf (Int.ofNat (N+1)),ih,exact_prod_range_succ (fun k=>f (Int.ofNat k)) (N+1),pow_two,pow_two]
    exact evenProdStepCF (f (Int.ofNat (N+1))) (prodRangeCF (fun k=>f (Int.ofNat k)) (N+1)) (f (Int.ofNat 0))
end Mul
section Add
variable {G:Type u}[AddCommGroup G]
theorem exact_sum_Ico_int_sub (b:Nat){M:Type u}[AddCommGroup M](f:Int→M) :
    sumIcoCF (fun n=>f n-f (Int.add n (Int.ofNat 1))) (Int.neg (Int.ofNat b)) (Int.ofNat b)=f (Int.neg (Int.ofNat b))-f (Int.ofNat b) := by
  let a:=Int.neg (Int.ofNat b)
  let L:=(Int.sub (Int.ofNat b) a).toNat
  let g:=fun k:Nat=>f (Int.add a (Int.ofNat k))
  have q:∀ k<L,f (Int.add a (Int.ofNat k))-f (Int.add (Int.add a (Int.ofNat k)) (Int.ofNat 1))=g k-g (k+1):=fun k _=>congrArg (fun z=>f (Int.add a (Int.ofNat k))-f z) (intNextCF a k)
  rw [sumIcoRangeCF]
  change sumRangeCF (fun k=>f (Int.add a (Int.ofNat k))-f (Int.add (Int.add a (Int.ofNat k)) (Int.ofNat 1))) L=f a-f (Int.ofNat b)
  rw [Peanlib.SignedIntervalFold.sumRangeCongrCF L _ _ q,exact_sum_range_sub' g L]
  unfold g L
  have h0 : Int.add a (Int.ofNat 0)=a := intAddZeroCF a
  have hL : Int.add a (Int.ofNat (Int.sub (Int.ofNat b) a).toNat)=Int.ofNat b := intervalEndpoint (symBoundCF b)
  exact (congrArg (fun x=>f x-f (Int.add a (Int.ofNat (Int.sub (Int.ofNat b) a).toNat))) h0).trans (congrArg (fun x=>f a-f x) hL)

theorem evenSumStepCF (x s a:G):x+x+((s+s)-a)=((s+x)+(s+x))-a := by
  rw [subEqCF (s+s) a,subEqCF ((s+x)+(s+x)) a]
  calc
    _=((x+x)+(s+s))+(-a):=(add_assoc _ _ _).symm
    _=((x+s)+(x+s))+(-a):=congrArg (·+(-a)) (addSwapMiddleCF x x s s)
    _=_:=congrArg (fun k=>(k+k)+(-a)) (add_comm x s)

theorem exact_sum_Icc_of_even_eq_range {f:Int→G}(hf:∀ z:Int,f (Int.neg z)=f z)(N:Nat):
    sumIccCF f (Int.neg (Int.ofNat N)) (Int.ofNat N) = (2:Nat) • (sumRangeCF (fun k=>f (Int.ofNat k)) (N+1)) - f (Int.ofNat 0) := by
  induction N with
  | zero=>
    change f (Int.ofNat 0)+0=(2:Nat) • sumRangeCF (fun k=>f (Int.ofNat k)) 1-f (Int.ofNat 0)
    rw [exact_sum_range_one,two_nsmul]
    exact (add_zero _).trans (subAddCancelCF _ _).symm
  | succ N ih=>
    have endpoints : sumIccCF f (Int.neg (Int.ofNat (N+1))) (Int.ofNat (N+1)) = f (Int.ofNat (N+1))+f (Int.neg (Int.ofNat (N+1)))+sumIccCF f (Int.neg (Int.ofNat N)) (Int.ofNat N) := exact_sum_Icc_succ_eq_add_endpoints (N:=N) f
    rw [endpoints,hf (Int.ofNat (N+1)),ih,exact_sum_range_succ (fun k=>f (Int.ofNat k)) (N+1),two_nsmul,two_nsmul]
    exact evenSumStepCF (f (Int.ofNat (N+1))) (sumRangeCF (fun k=>f (Int.ofNat k)) (N+1)) (f (Int.ofNat 0))
end Add
end Peanlib.SignedIntervalGroupFold
#print axioms Peanlib.SignedIntervalGroupFold.exact_prod_Ico_int_div
#print axioms Peanlib.SignedIntervalGroupFold.exact_sum_Ico_int_sub
#print axioms Peanlib.SignedIntervalGroupFold.exact_prod_Icc_of_even_eq_range
#print axioms Peanlib.SignedIntervalGroupFold.exact_sum_Icc_of_even_eq_range
#print axioms pow_two
#print axioms two_nsmul

#print axioms Peanlib.SignedIntervalGroupFold.intNextCF
#print axioms Peanlib.SignedIntervalGroupFold.evenProdStepCF
#print axioms Peanlib.SignedIntervalGroupFold.evenSumStepCF
