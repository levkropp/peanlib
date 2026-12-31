import GroupPowerPort
import Mathlib.Algebra.Order.Ring.Abs
namespace Peanlib.CloudOrderedGroupMagnitude
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower
universe u
private def intAbs (n:Int) : Int := @max Int Int.instMax n (Int.neg n)
private theorem intAbsOfNat (k:Nat) : intAbs (Int.ofNat k)=Int.ofNat k := by
  cases k <;> rfl
private theorem intAbsNegSucc (k:Nat) : intAbs (Int.negSucc k)=Int.ofNat (k+1) := rfl

section Mul
variable {G:Type u} [g:CommGroup G] [o:LinearOrder G] [s:IsOrderedMonoid G]
local instance (priority:=4000) cleanPO : PartialOrder G := o.toPartialOrder
local instance (priority:=4000) cleanMax : Max G := o.toMax
local instance (priority:=4000) cleanDecLE : DecidableLE G := o.toDecidableLE
local instance (priority:=4000) cleanG : Group G := g.toGroup
local instance (priority:=4000) cleanCM : CommMonoid G := g.toCommMonoid
local instance (priority:=4000) cleanD : DivInvMonoid G := cleanG.toDivInvMonoid
local instance (priority:=4000) cleanM : Monoid G := cleanD.toMonoid
local instance (priority:=4000) cleanOne : One G := cleanM.toMulOneClass.toOne
local instance (priority:=4000) cleanMul : Mul G := cleanM.toMulOneClass.toMul
local instance (priority:=4000) cleanInv : Inv G := cleanD.toInv
local instance (priority:=4000) cleanPow : Pow G Nat := @NPow.toPow G cleanCM.toMonoid.toNPow
local instance (priority:=4000) cleanZPow : Pow G Int := @ZPow.toPow G cleanD.toZPow
private def mabsCF (a:G) : G := max a a⁻¹
private theorem maxR {a b:G} (h:a≤b) : max a b=b := by rw [o.max_def,if_pos h]
private theorem maxL {a b:G} (h:b≤a) : max a b=a := by
  by_cases e:a≤b
  · exact (maxR e).trans (le_antisymm h e)
  · rw [o.max_def,if_neg e]
private theorem powLe {a b:G} (h:a≤b) (n:Nat) : a^n≤b^n := by
  refine propagate (fun k=>a^k≤b^k) ?_ ?_ n
  · rw [pow_zero,pow_zero]
  · intro k ih;rw [pow_succ,pow_succ]
    exact le_trans (s.mul_le_mul_left _ _ ih a) (s.mul_le_mul_right _ _ h (b^k))
private theorem invPow (a:G) (n:Nat) : (a⁻¹)^n=(a^n)⁻¹ := by
  have h:(a⁻¹)^n*a^n=1:=by rw [←commutativeProductPower,cleanG.inv_mul_cancel,onePower]
  have e:=congrArg (fun z:G=>z*(a^n)⁻¹) h
  rw [mul_assoc,mul_inv_cancel,mul_one,one_mul] at e
  exact e
private theorem mabsInv (a:G) : mabsCF a⁻¹=mabsCF a := by
  unfold mabsCF
  rw [inv_inv]
  rcases o.le_total a a⁻¹ with h|h
  · rw [maxL h,maxR h]
  · rw [maxR h,maxL h]
theorem mabsPow (n:Nat) (a:G) : mabsCF (a^n)=(mabsCF a)^n := by
  unfold mabsCF
  rw [←invPow]
  rcases o.le_total a a⁻¹ with h|h
  · rw [maxR (powLe h n),maxR h]
  · rw [maxL (powLe h n),maxL h]
theorem mabsZpow (n:Int) (a:G) : mabsCF (a^n)=(mabsCF a)^(intAbs n) := by
  cases n with
  | ofNat k=>
    rw [intAbsOfNat]
    change mabsCF (a^(k:Int))=(mabsCF a)^(k:Int)
    rw [natCastZPower,natCastZPower,mabsPow]
  | negSucc k=>
    rw [intAbsNegSucc,negSuccZPower,mabsInv]
    change mabsCF (a^(k+1:Nat))=(mabsCF a)^((k+1:Nat):Int)
    rw [natCastZPower,mabsPow]
end Mul

section Add
variable {G:Type u} [g:AddCommGroup G] [o:LinearOrder G] [s:IsOrderedAddMonoid G]
local instance (priority:=4000) cleanPOA : PartialOrder G := o.toPartialOrder
local instance (priority:=4000) cleanMaxA : Max G := o.toMax
local instance (priority:=4000) cleanDecLEA : DecidableLE G := o.toDecidableLE
local instance (priority:=4000) cleanAG : AddGroup G := g.toAddGroup
local instance (priority:=4000) cleanACM : AddCommMonoid G := g.toAddCommMonoid
local instance (priority:=4000) cleanSN : SubNegMonoid G := cleanAG.toSubNegMonoid
local instance (priority:=4000) cleanAM : AddMonoid G := cleanSN.toAddMonoid
local instance (priority:=4000) cleanZero : Zero G := cleanAM.toAddZeroClass.toZero
local instance (priority:=4000) cleanAdd : Add G := cleanAM.toAddZeroClass.toAdd
local instance (priority:=4000) cleanNSMul : SMul Nat G := @NSMul.toSMul G cleanAM.toNSMul
local instance (priority:=4000) cleanZSMul : SMul Int G := @ZSMul.toSMul G cleanSN.toZSMul
local instance (priority:=4000) cleanNeg : Neg G := cleanSN.toNeg
private def absCF (a:G) : G := max a (-a)
private theorem maxRA {a b:G} (h:a≤b) : max a b=b := by rw [o.max_def,if_pos h]
private theorem maxLA {a b:G} (h:b≤a) : max a b=a := by
  by_cases e:a≤b
  · exact (maxRA e).trans (le_antisymm h e)
  · rw [o.max_def,if_neg e]
private theorem smulLe {a b:G} (h:a≤b) (n:Nat) : n•a≤n•b := by
  refine propagate (fun k=>k•a≤k•b) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul]
  · intro k ih;rw [succ_nsmul,succ_nsmul]
    exact le_trans (s.add_le_add_left _ _ ih a) (s.add_le_add_right _ _ h (k•b))
private theorem negSmul (a:G) (n:Nat) : n•(-a)= -(n•a) := by
  have h:n•(-a)+n•a=0:=sumScalarEqZero n (g.toAddGroup.neg_add_cancel a)
  have e:=congrArg (fun z:G=>z+ -(n•a)) h
  rw [add_assoc,add_neg_cancel,add_zero,zero_add] at e
  exact e
private theorem absNeg (a:G) : absCF (-a)=absCF a := by
  unfold absCF
  rw [neg_neg]
  rcases o.le_total a (-a) with h|h
  · rw [maxLA h,maxRA h]
  · rw [maxRA h,maxLA h]
theorem absNSmul (n:Nat) (a:G) : absCF (n•a)=n•absCF a := by
  unfold absCF
  rw [←negSmul]
  rcases o.le_total a (-a) with h|h
  · rw [maxRA (smulLe h n),maxRA h]
  · rw [maxLA (smulLe h n),maxLA h]
theorem absZSmul (n:Int) (a:G) : absCF (n•a)=(intAbs n)•absCF a := by
  cases n with
  | ofNat k=>
    rw [intAbsOfNat]
    change absCF ((k:Int)•a)=(k:Int)•absCF a
    rw [natCastScalar,natCastScalar,absNSmul]
  | negSucc k=>
    rw [intAbsNegSucc,negSuccScalar,absNeg]
    change absCF ((k+1:Nat)•a)=((k+1:Nat):Int)•absCF a
    rw [natCastScalar,absNSmul]
end Add
end Peanlib.CloudOrderedGroupMagnitude
namespace Peanlib.CloudOrderedGroupMagnitude
#print axioms intAbs
#print axioms intAbsOfNat
#print axioms intAbsNegSucc
#print axioms mabsCF
#print axioms maxR
#print axioms maxL
#print axioms powLe
#print axioms invPow
#print axioms mabsInv
#print axioms absCF
#print axioms maxRA
#print axioms maxLA
#print axioms smulLe
#print axioms negSmul
#print axioms absNeg
end Peanlib.CloudOrderedGroupMagnitude
