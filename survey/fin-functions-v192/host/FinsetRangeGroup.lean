import FinsetRangeLaws
open Peanlib.FinBigOps Peanlib.FinNatRangeFold Peanlib.FinsetRangeLaws
namespace Peanlib.FinsetRangeGroup
universe u
set_option maxHeartbeats 0

abbrev divInvCF {G:Type u}[CommGroup G] : DivInvMonoid G := (inferInstance:CommGroup G).toGroup.toDivInvMonoid
local instance (priority:=10000) cleanDiv (G:Type u)[CommGroup G] : Div G := (divInvCF (G:=G)).toDiv
local instance (priority:=10000) cleanInv (G:Type u)[CommGroup G] : Inv G := (divInvCF (G:=G)).toInv
local instance (priority:=10000) cleanOne (G:Type u)[CommGroup G] : One G := (divInvCF (G:=G)).toMonoid.toMulOneClass.toOne
local instance (priority:=10000) cleanMul (G:Type u)[CommGroup G] : Mul G := (divInvCF (G:=G)).toMonoid.toMulOneClass.toMul

section Mul
variable {G:Type u}[CommGroup G]
theorem divEqCF (a b:G):a/b=a*b⁻¹ := @DivInvMonoid.div_eq_mul_inv G divInvCF a b
theorem mulInvCF (a:G):a*a⁻¹=1 := (mul_comm _ _).trans (Group.inv_mul_cancel a)
theorem divSelfCF (a:G):a/a=1 := (divEqCF a a).trans (mulInvCF a)
theorem mulSwapMiddleCF (a b c d:G):(a*b)*(c*d)=(a*c)*(b*d) :=
  (mul_assoc _ _ _).trans ((congrArg (a*·) (mul_assoc _ _ _).symm).trans ((congrArg (fun x=>a*(x*d)) (mul_comm b c)).trans ((congrArg (a*·) (mul_assoc _ _ _)).trans (mul_assoc _ _ _).symm)))
theorem mulDivStepCF (x y z:G): (x/z)*(y/x)=y/z := by
  rw [divEqCF x z,divEqCF y x,divEqCF y z]
  calc
    _=(x*z⁻¹)*(x⁻¹*y):=congrArg ((x*z⁻¹)*·) (mul_comm _ _)
    _=(x*x⁻¹)*(z⁻¹*y):=mulSwapMiddleCF _ _ _ _
    _=1*(z⁻¹*y):=congrArg (·*(z⁻¹*y)) (mulInvCF x)
    _=_:=(one_mul _).trans (mul_comm _ _)
theorem mulDivRevStepCF (x y z:G): (z/x)*(x/y)=z/y := by
  rw [divEqCF z x,divEqCF x y,divEqCF z y]
  calc
    _=(x⁻¹*z)*(x*y⁻¹):=congrArg (·*(x*y⁻¹)) (mul_comm _ _)
    _=(x⁻¹*x)*(z*y⁻¹):=mulSwapMiddleCF _ _ _ _
    _=1*(z*y⁻¹):=congrArg (·*(z*y⁻¹)) (Group.inv_mul_cancel x)
    _=_:=one_mul _
theorem mulDivCancelCF (a b:G):a*(b/a)=b := by
  rw [divEqCF b a]
  exact (mul_left_comm _ _ _).trans ((congrArg (b*·) (mulInvCF a)).trans (mul_one _))
theorem divMulCancelCF (a b:G):(a*b)/a=b := by
  rw [divEqCF (a*b) a]
  exact (mul_comm a b ▸ (mul_assoc b a a⁻¹)).trans ((congrArg (b*·) (mulInvCF a)).trans (mul_one _))
theorem rangeProdCongrCF (n:Nat)(f g:Nat→G)(h:∀ i<n,f i=g i):prodRangeCF f n=prodRangeCF g n :=
  (exact_prod_range f).trans ((prodCongr (fun i:Fin n=>f i.val) (fun i:Fin n=>g i.val) (fun i=>h i.val i.isLt)).trans (exact_prod_range g).symm)

theorem exact_prod_range_div (f:Nat→G)(n:Nat):prodRangeCF (fun i=>f (i+1)/f i) n=f n/f 0 :=
  exact_prod_range_induction _ (fun i=>f i/f 0) (divSelfCF _) n (fun k _=>(mulDivStepCF (f k) (f (k+1)) (f 0)).symm)
theorem exact_prod_range_div' (f:Nat→G)(n:Nat):prodRangeCF (fun i=>f i/f (i+1)) n=f 0/f n :=
  exact_prod_range_induction _ (fun i=>f 0/f i) (divSelfCF _) n (fun k _=>(mulDivRevStepCF (f k) (f (k+1)) (f 0)).symm)
theorem exact_eq_prod_range_div (f:Nat→G)(n:Nat):f n=f 0*prodRangeCF (fun i=>f (i+1)/f i) n :=
  ((congrArg (f 0*·) (exact_prod_range_div f n)).trans (mulDivCancelCF _ _)).symm
theorem exact_eq_prod_range_div' (f:Nat→G)(n:Nat): f n=prodRangeCF (fun i=>@ite G (i=0) (Nat.decEq i 0) (f 0) (f i/f (Nat.sub i 1))) (n+1) := by
  let u:=fun i:Nat=>@ite G (i=0) (Nat.decEq i 0) (f 0) (f i/f (Nat.sub i 1))
  have hu:∀ i<n,u (i+1)=f (i+1)/f i:=fun i _=>if_neg (fun e=>Nat.noConfusion e)
  exact (exact_eq_prod_range_div f n).trans ((mul_comm _ _).trans ((congrArg (·*f 0) (rangeProdCongrCF n (fun i=>u (i+1)) (fun i=>f (i+1)/f i) hu).symm).trans (exact_prod_range_succ' u n).symm))
theorem exact_prod_range_add_div_prod_range (f:Nat→G)(n m:Nat):prodRangeCF f (n+m)/prodRangeCF f n=prodRangeCF (fun k=>f (n+k)) m :=
  (congrArg (·/prodRangeCF f n) (exact_prod_range_add f n m)).trans (divMulCancelCF _ _)
end Mul

abbrev subNegCF {G:Type u}[AddCommGroup G] : SubNegMonoid G := (inferInstance:AddCommGroup G).toAddGroup.toSubNegMonoid
local instance (priority:=10000) cleanSub (G:Type u)[AddCommGroup G] : Sub G := (subNegCF (G:=G)).toSub
local instance (priority:=10000) cleanNeg (G:Type u)[AddCommGroup G] : Neg G := (subNegCF (G:=G)).toNeg
local instance (priority:=10000) cleanZero (G:Type u)[AddCommGroup G] : Zero G := (subNegCF (G:=G)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanAdd (G:Type u)[AddCommGroup G] : Add G := (subNegCF (G:=G)).toAddMonoid.toAddZeroClass.toAdd
section Add
variable {G:Type u}[AddCommGroup G]
theorem subEqCF (a b:G):a-b=a+(-b) := @SubNegMonoid.sub_eq_add_neg G subNegCF a b
theorem addNegCF (a:G):a+(-a)=0 := (add_comm _ _).trans (AddGroup.neg_add_cancel a)
theorem subSelfCF (a:G):a-a=0 := (subEqCF a a).trans (addNegCF a)
theorem addSwapMiddleCF (a b c d:G):(a+b)+(c+d)=(a+c)+(b+d) :=
  (add_assoc _ _ _).trans ((congrArg (a+·) (add_assoc _ _ _).symm).trans ((congrArg (fun x=>a+(x+d)) (add_comm b c)).trans ((congrArg (a+·) (add_assoc _ _ _)).trans (add_assoc _ _ _).symm)))
theorem addSubStepCF (x y z:G): (x-z)+(y-x)=y-z := by
  rw [subEqCF x z,subEqCF y x,subEqCF y z]
  calc
    _=(x+(-z))+((-x)+y):=congrArg ((x+(-z))+·) (add_comm _ _)
    _=(x+(-x))+((-z)+y):=addSwapMiddleCF _ _ _ _
    _=0+((-z)+y):=congrArg (·+((-z)+y)) (addNegCF x)
    _=_:=(zero_add _).trans (add_comm _ _)
theorem addSubRevStepCF (x y z:G): (z-x)+(x-y)=z-y := by
  rw [subEqCF z x,subEqCF x y,subEqCF z y]
  calc
    _=((-x)+z)+(x+(-y)):=congrArg (·+(x+(-y))) (add_comm _ _)
    _=((-x)+x)+(z+(-y)):=addSwapMiddleCF _ _ _ _
    _=0+(z+(-y)):=congrArg (·+(z+(-y))) (AddGroup.neg_add_cancel x)
    _=_:=zero_add _
theorem addSubCancelCF (a b:G):a+(b-a)=b := by
  rw [subEqCF b a]
  exact (add_left_comm _ _ _).trans ((congrArg (b+·) (addNegCF a)).trans (add_zero _))
theorem subAddCancelCF (a b:G):(a+b)-a=b := by
  rw [subEqCF (a+b) a]
  calc
    _=(b+a)+(-a):=congrArg (·+(-a)) (add_comm _ _)
    _=b+(a+(-a)):=add_assoc _ _ _
    _=b+0:=congrArg (b+·) (addNegCF a)
    _=b:=add_zero _
theorem rangeSumCongrCF (n:Nat)(f g:Nat→G)(h:∀ i<n,f i=g i):sumRangeCF f n=sumRangeCF g n :=
  (exact_sum_range f).trans ((sumCongr (fun i:Fin n=>f i.val) (fun i:Fin n=>g i.val) (fun i=>h i.val i.isLt)).trans (exact_sum_range g).symm)

theorem exact_sum_range_sub (f:Nat→G)(n:Nat):sumRangeCF (fun i=>f (i+1)-f i) n=f n-f 0 :=
  exact_sum_range_induction _ (fun i=>f i-f 0) (subSelfCF _) n (fun k _=>(addSubStepCF (f k) (f (k+1)) (f 0)).symm)
theorem exact_sum_range_sub' (f:Nat→G)(n:Nat):sumRangeCF (fun i=>f i-f (i+1)) n=f 0-f n :=
  exact_sum_range_induction _ (fun i=>f 0-f i) (subSelfCF _) n (fun k _=>(addSubRevStepCF (f k) (f (k+1)) (f 0)).symm)
theorem exact_eq_sum_range_sub (f:Nat→G)(n:Nat):f n=f 0+sumRangeCF (fun i=>f (i+1)-f i) n :=
  ((congrArg (f 0+·) (exact_sum_range_sub f n)).trans (addSubCancelCF _ _)).symm
theorem exact_eq_sum_range_sub' (f:Nat→G)(n:Nat): f n=sumRangeCF (fun i=>@ite G (i=0) (Nat.decEq i 0) (f 0) (f i-f (Nat.sub i 1))) (n+1) := by
  let u:=fun i:Nat=>@ite G (i=0) (Nat.decEq i 0) (f 0) (f i-f (Nat.sub i 1))
  have hu:∀ i<n,u (i+1)=f (i+1)-f i:=fun i _=>if_neg (fun e=>Nat.noConfusion e)
  exact (exact_eq_sum_range_sub f n).trans ((add_comm _ _).trans ((congrArg (·+f 0) (rangeSumCongrCF n (fun i=>u (i+1)) (fun i=>f (i+1)-f i) hu).symm).trans (exact_sum_range_succ' u n).symm))
theorem exact_sum_range_add_sub_sum_range (f:Nat→G)(n m:Nat):sumRangeCF f (n+m)-sumRangeCF f n=sumRangeCF (fun k=>f (n+k)) m :=
  (congrArg (·-sumRangeCF f n) (exact_sum_range_add f n m)).trans (subAddCancelCF _ _)
end Add
end Peanlib.FinsetRangeGroup
#print axioms Peanlib.FinsetRangeGroup.exact_prod_range_div
#print axioms Peanlib.FinsetRangeGroup.exact_prod_range_div'
#print axioms Peanlib.FinsetRangeGroup.exact_eq_prod_range_div
#print axioms Peanlib.FinsetRangeGroup.exact_eq_prod_range_div'
#print axioms Peanlib.FinsetRangeGroup.exact_prod_range_add_div_prod_range
#print axioms Peanlib.FinsetRangeGroup.exact_sum_range_sub
#print axioms Peanlib.FinsetRangeGroup.exact_sum_range_sub'
#print axioms Peanlib.FinsetRangeGroup.exact_eq_sum_range_sub
#print axioms Peanlib.FinsetRangeGroup.exact_eq_sum_range_sub'
#print axioms Peanlib.FinsetRangeGroup.exact_sum_range_add_sub_sum_range

#print axioms Peanlib.FinsetRangeGroup.mulDivStepCF
#print axioms Peanlib.FinsetRangeGroup.mulDivRevStepCF
#print axioms Peanlib.FinsetRangeGroup.divSelfCF
#print axioms Peanlib.FinsetRangeGroup.addSubStepCF
#print axioms Peanlib.FinsetRangeGroup.addSubRevStepCF
#print axioms Peanlib.FinsetRangeGroup.subSelfCF

#print axioms Peanlib.FinsetRangeGroup.rangeProdCongrCF
#print axioms Peanlib.FinsetRangeGroup.rangeSumCongrCF
#print axioms Nat.succ_ne_zero
