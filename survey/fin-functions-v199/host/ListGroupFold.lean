import ListIndexFold
import FinsetRangeGroup
open Peanlib.ListIndexFold Peanlib.ListHomFold
namespace Peanlib.ListGroupFold
universe u
set_option maxHeartbeats 0
abbrev groupDivCF {G:Type u}[Group G]:DivInvMonoid G:=(inferInstance:Group G).toDivInvMonoid
local instance (priority:=10000) cleanDiv (G:Type u)[Group G]:Div G:=(groupDivCF (G:=G)).toDiv
local instance (priority:=10000) cleanInv (G:Type u)[Group G]:Inv G:=(groupDivCF (G:=G)).toInv
local instance (priority:=10000) cleanOne (G:Type u)[Group G]:One G:=(groupDivCF (G:=G)).toMonoid.toMulOneClass.toOne
local instance (priority:=10000) cleanMul (G:Type u)[Group G]:Mul G:=(groupDivCF (G:=G)).toMonoid.toMulOneClass.toMul

section Mul
variable {G:Type u}[Group G]
theorem divEqCF (a b:G):a/b=a*b⁻¹ := @DivInvMonoid.div_eq_mul_inv G groupDivCF a b
theorem mulInvCF (a:G):a*a⁻¹=1 := (congrArg (·*a⁻¹) (inv_inv a)).symm.trans (Group.inv_mul_cancel (a⁻¹))
theorem divSelfCF (a:G):a/a=1 := (divEqCF a a).trans (mulInvCF a)
theorem mulDivRevCF (a b c:G):(a/b)*(b/c)=a/c := by
  rw [divEqCF a b,divEqCF b c,divEqCF a c]
  calc
    _=a*(b⁻¹*(b*c⁻¹)) := mul_assoc _ _ _
    _=a*((b⁻¹*b)*c⁻¹) := congrArg (a*·) (mul_assoc _ _ _).symm
    _=a*c⁻¹ := congrArg (a*·) ((congrArg (·*c⁻¹) (Group.inv_mul_cancel b)).trans (one_mul _))

theorem exact_prod_drop_succ (l:List G)(i:Nat)(h:i<l.length):(l.drop (i+1)).prod=(l.get ⟨i,h⟩)⁻¹*(l.drop i).prod := by
  let a:=l.get ⟨i,h⟩
  have e:(l.drop i).prod=a*(l.drop (i+1)).prod:=congrArg List.prod (dropStepPA l i h)
  calc
    _=1*(l.drop (i+1)).prod := (one_mul _).symm
    _=(a⁻¹*a)*(l.drop (i+1)).prod := congrArg (·*(l.drop (i+1)).prod) (Group.inv_mul_cancel a).symm
    _=a⁻¹*(a*(l.drop (i+1)).prod) := mul_assoc _ _ _
    _=_ := congrArg (a⁻¹*·) e.symm

theorem exact_prod_range_div' (n:Nat)(f:Nat→G):((List.range n).map (fun k=>f k/f (k+1))).prod=f 0/f n := by
  induction n with
  | zero=>exact (divSelfCF _).symm
  | succ n ih=>rw [exact_prod_range_succ,ih];exact mulDivRevCF _ _ _
end Mul
section CommMul
variable {G:Type u}[CommGroup G]
theorem exact_prod_range_div (n:Nat)(f:Nat→G):((List.range n).map (fun k=>f (k+1)/f k)).prod=f n/f 0 := by
  induction n with
  | zero=>exact (divSelfCF _).symm
  | succ n ih=>rw [exact_prod_range_succ,ih,mul_comm];exact mulDivRevCF _ _ _

theorem exact_prod_set' (l:List G)(n:Nat)(a:G):(l.set n a).prod=l.prod*(if h:n<l.length then (l.get ⟨n,h⟩)⁻¹*a else 1):=by
  cases Nat.lt_or_ge n l.length with
  | inl h=>
    rw [dif_pos h,exact_prod_set,if_pos h,exact_prod_drop_succ l n h]
    let k:=l.get ⟨n,h⟩
    calc
      _=((l.take n).prod*a)*(k⁻¹*(l.drop n).prod) := rfl
      _=((l.take n).prod*(l.drop n).prod)*(k⁻¹*a) := by
        rw [mul_comm k⁻¹ (l.drop n).prod,mul_assoc,←mul_assoc a (l.drop n).prod k⁻¹,mul_comm a (l.drop n).prod,mul_assoc,←mul_assoc (l.take n).prod (l.drop n).prod, mul_comm a k⁻¹]
      _=_ := congrArg (·*(k⁻¹*a)) (exact_prod_take_mul_prod_drop l n)
  | inr h=>rw [dif_neg (Nat.not_lt_of_ge h),setOutsideCF l n a h,mul_one]
end CommMul

abbrev groupSubCF {G:Type u}[AddGroup G]:SubNegMonoid G:=(inferInstance:AddGroup G).toSubNegMonoid
local instance (priority:=10000) cleanSub (G:Type u)[AddGroup G]:Sub G:=(groupSubCF (G:=G)).toSub
local instance (priority:=10000) cleanNeg (G:Type u)[AddGroup G]:Neg G:=(groupSubCF (G:=G)).toNeg
local instance (priority:=10000) cleanZero (G:Type u)[AddGroup G]:Zero G:=(groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanAdd (G:Type u)[AddGroup G]:Add G:=(groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toAdd
section Add
variable {G:Type u}[AddGroup G]
theorem subEqCF (a b:G):a-b=a+(-b) := @SubNegMonoid.sub_eq_add_neg G groupSubCF a b
theorem addNegCF (a:G):a+(-a)=0 := (congrArg (·+(-a)) (neg_neg a)).symm.trans (AddGroup.neg_add_cancel (-a))
theorem subSelfCF (a:G):a-a=0 := (subEqCF a a).trans (addNegCF a)
theorem addSubRevCF (a b c:G):(a-b)+(b-c)=a-c := by
  rw [subEqCF a b,subEqCF b c,subEqCF a c]
  calc
    _=a+((-b)+(b+(-c))) := add_assoc _ _ _
    _=a+(((-b)+b)+(-c)) := congrArg (a+·) (add_assoc _ _ _).symm
    _=a+(-c) := congrArg (a+·) ((congrArg (·+(-c)) (AddGroup.neg_add_cancel b)).trans (zero_add _))

theorem exact_sum_drop_succ (l:List G)(i:Nat)(h:i<l.length):(l.drop (i+1)).sum=-(l.get ⟨i,h⟩)+(l.drop i).sum := by
  let a:=l.get ⟨i,h⟩
  have e:(l.drop i).sum=a+(l.drop (i+1)).sum:=congrArg List.sum (dropStepPA l i h)
  calc
    _=0+(l.drop (i+1)).sum := (zero_add _).symm
    _=((-a)+a)+(l.drop (i+1)).sum := congrArg (·+(l.drop (i+1)).sum) (AddGroup.neg_add_cancel a).symm
    _=(-a)+(a+(l.drop (i+1)).sum) := add_assoc _ _ _
    _=_ := congrArg ((-a)+·) e.symm

theorem exact_sum_range_sub' (n:Nat)(f:Nat→G):((List.range n).map (fun k=>f k-f (k+1))).sum=f 0-f n := by
  induction n with
  | zero=>exact (subSelfCF _).symm
  | succ n ih=>rw [exact_sum_range_succ,ih];exact addSubRevCF _ _ _
end Add
section CommAdd
variable {G:Type u}[AddCommGroup G]
theorem exact_sum_range_sub (n:Nat)(f:Nat→G):((List.range n).map (fun k=>f (k+1)-f k)).sum=f n-f 0 := by
  induction n with
  | zero=>exact (subSelfCF _).symm
  | succ n ih=>rw [exact_sum_range_succ,ih,add_comm];exact addSubRevCF _ _ _

theorem exact_sum_set' (l:List G)(n:Nat)(a:G):(l.set n a).sum=l.sum+(if h:n<l.length then -(l.get ⟨n,h⟩)+a else 0):=by
  cases Nat.lt_or_ge n l.length with
  | inl h=>
    rw [dif_pos h,exact_sum_set,if_pos h,exact_sum_drop_succ l n h]
    let k:=l.get ⟨n,h⟩
    calc
      _=((l.take n).sum+a)+((-k)+(l.drop n).sum) := rfl
      _=((l.take n).sum+(l.drop n).sum)+((-k)+a) := by
        rw [add_comm (-k) (l.drop n).sum,add_assoc,←add_assoc a (l.drop n).sum (-k),add_comm a (l.drop n).sum,add_assoc,←add_assoc (l.take n).sum (l.drop n).sum,add_comm a (-k)]
      _=_ := congrArg (·+((-k)+a)) (exact_sum_take_add_sum_drop l n)
  | inr h=>rw [dif_neg (Nat.not_lt_of_ge h),setOutsideCF l n a h,add_zero]
end CommAdd
end Peanlib.ListGroupFold
#print axioms Peanlib.ListGroupFold.exact_prod_drop_succ
#print axioms Peanlib.ListGroupFold.exact_prod_range_div'
#print axioms Peanlib.ListGroupFold.exact_prod_range_div
#print axioms Peanlib.ListGroupFold.exact_prod_set'
#print axioms Peanlib.ListGroupFold.exact_sum_drop_succ
#print axioms Peanlib.ListGroupFold.exact_sum_range_sub'
#print axioms Peanlib.ListGroupFold.exact_sum_range_sub
#print axioms Peanlib.ListGroupFold.exact_sum_set'