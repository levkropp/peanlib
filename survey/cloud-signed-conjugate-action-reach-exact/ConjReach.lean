import PowOrderPort
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Action.Defs
namespace Peanlib.CloudConjReach
open Peanlib.CloudNatCastMapPrime
universe u v
variable {G:Type u}
section Monoid
variable [Monoid G] {a x y:G}
theorem semiPow (h:SemiconjBy a x y) (n:Nat) : SemiconjBy a (x^n) (y^n) := by
  refine propagate (fun k=>SemiconjBy a (x^k) (y^k)) ?_ ?_ n
  · change a*x^0=y^0*a
    rw [pow_zero,pow_zero,mul_one,one_mul]
  · intro k ih
    change a*(x^(k+1))=y^(k+1)*a
    rw [pow_succ,pow_succ,←mul_assoc,show a*x^k=y^k*a from ih,mul_assoc,show a*x=y*a from h,mul_assoc]
end Monoid
section AddMonoid
variable [AddMonoid G] {a x y:G}
theorem semiSMul (h:AddSemiconjBy a x y) (n:Nat) : AddSemiconjBy a (n•x) (n•y) := by
  refine propagate (fun k=>AddSemiconjBy a (k•x) (k•y)) ?_ ?_ n
  · change a+0•x=0•y+a
    rw [zero_nsmul,zero_nsmul,add_zero,zero_add]
  · intro k ih
    change a+((k+1)•x)=(k+1)•y+a
    rw [succ_nsmul,succ_nsmul,←add_assoc,show a+k•x=k•y+a from ih,add_assoc,show a+x=y+a from h,add_assoc]
end AddMonoid
section Group
variable [g:Group G] {a x y:G}
local instance (priority:=4000) suppliedDivInv : DivInvMonoid G := g.toDivInvMonoid
local instance (priority:=4000) suppliedMonoid : Monoid G := g.toDivInvMonoid.toMonoid
local instance (priority:=4000) suppliedInv : Inv G := g.toDivInvMonoid.toInv
local instance (priority:=4000) suppliedMul : Mul G := g.toDivInvMonoid.toMonoid.toMulOneClass.toMul
local instance (priority:=4000) suppliedOne : One G := g.toDivInvMonoid.toMonoid.toMulOneClass.toOne
private theorem invSemi (h:SemiconjBy a x y) : SemiconjBy a x⁻¹ y⁻¹ := by
  change a*x⁻¹=y⁻¹*a
  have hc : y*(a*x⁻¹)*x=y*(y⁻¹*a)*x := by
    calc
      y*(a*x⁻¹)*x = y*(a*(x⁻¹*x)) := by rw [mul_assoc,mul_assoc]
      _=y*a := by rw [inv_mul_cancel,mul_one]
      _=a*x := h.symm
      _=y*(y⁻¹*a)*x := by rw [←mul_assoc y y⁻¹ a,mul_inv_cancel,one_mul]
  exact mul_left_cancel (mul_right_cancel hc)
theorem semiZPow (h:SemiconjBy a x y) : ∀ m:Int,SemiconjBy a (x^m) (y^m) := by
  intro m
  cases m with
  | ofNat n=> change SemiconjBy a (x^(n:Int)) (y^(n:Int)); rw [zpow_natCast,zpow_natCast];exact semiPow h n
  | negSucc n=>rw [zpow_negSucc,zpow_negSucc];exact invSemi (semiPow h (n+1))
private theorem symmComm {a b:G} (h:Commute a b) : Commute b a := h.symm
variable {b:G}
theorem zright (h:Commute a b) (m:Int) : Commute a (b^m) := semiZPow h m
theorem zleft (h:Commute a b) (m:Int) : Commute (a^m) b := symmComm (zright (symmComm h) m)
theorem zz (h:Commute a b) (m n:Int) : Commute (a^m) (b^n) := zright (zleft h m) n
theorem selfZ (a:G) (n:Int) : Commute a (a^n) := zright (show Commute a a from rfl) n
theorem zSelf (a:G) (n:Int) : Commute (a^n) a := zleft (show Commute a a from rfl) n
theorem zzSelf (a:G) (m n:Int) : Commute (a^m) (a^n) := zz (show Commute a a from rfl) m n
theorem invPowComm (a:G) (m n:Nat) : a⁻¹^m*a^n=a^n*a⁻¹^m := by
  have h:Commute a⁻¹ a := symmComm (show Commute a a⁻¹ from invSemi (show SemiconjBy a a a from rfl))
  have h2:Commute (a⁻¹^m) a := symmComm (show Commute a (a⁻¹^m) from semiPow (symmComm h) m)
  exact semiPow h2 n
end Group
section AddGroup
variable [g:AddGroup G] {a x y:G}
local instance (priority:=4000) suppliedSubNeg : SubNegMonoid G := g.toSubNegMonoid
local instance (priority:=4000) suppliedAddMonoid : AddMonoid G := g.toSubNegMonoid.toAddMonoid
local instance (priority:=4000) suppliedNeg : Neg G := g.toSubNegMonoid.toNeg
local instance (priority:=4000) suppliedAdd : Add G := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAdd
local instance (priority:=4000) suppliedZero : Zero G := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
private theorem negSemi (h:AddSemiconjBy a x y) : AddSemiconjBy a (-x) (-y) := by
  change a+(-x)=(-y)+a
  have hc : y+(a+(-x))+x=y+((-y)+a)+x := by
    calc
      y+(a+(-x))+x = y+(a+((-x)+x)) := by rw [add_assoc,add_assoc]
      _=y+a := by rw [neg_add_cancel,add_zero]
      _=a+x := h.symm
      _=y+((-y)+a)+x := by rw [←add_assoc y (-y) a,add_neg_cancel,zero_add]
  exact add_left_cancel (add_right_cancel hc)
theorem semiZSMul (h:AddSemiconjBy a x y) : ∀ m:Int,AddSemiconjBy a (m•x) (m•y) := by
  intro m
  cases m with
  | ofNat n=> change AddSemiconjBy a ((n:Int)•x) ((n:Int)•y); rw [natCast_zsmul,natCast_zsmul];exact semiSMul h n
  | negSucc n=>rw [negSucc_zsmul,negSucc_zsmul];exact negSemi (semiSMul h (n+1))
private theorem symmAdd {a b:G} (h:AddCommute a b) : AddCommute b a := h.symm
variable {b:G}
theorem zrAdd (h:AddCommute a b) (m:Int) : AddCommute a (m•b) := semiZSMul h m
theorem zlAdd (h:AddCommute a b) (m:Int) : AddCommute (m•a) b := symmAdd (zrAdd (symmAdd h) m)
theorem zzAdd (h:AddCommute a b) (m n:Int) : AddCommute (m•a) (n•b) := zrAdd (zlAdd h m) n
theorem selfZAdd (a:G) (n:Int) : AddCommute a (n•a) := zrAdd (show AddCommute a a from rfl) n
theorem zSelfAdd (a:G) (n:Int) : AddCommute (n•a) a := zlAdd (show AddCommute a a from rfl) n
theorem zzSelfAdd (a:G) (m n:Int) : AddCommute (m•a) (n•a) := zzAdd (show AddCommute a a from rfl) m n
theorem negSMulComm (a:G) (m n:Nat) : m•(-a)+n•a=n•a+m•(-a) := by
  have h:AddCommute (-a) a := symmAdd (show AddCommute a (-a) from negSemi (show AddSemiconjBy a a a from rfl))
  have h2:AddCommute (m•(-a)) a := symmAdd (show AddCommute a (m•(-a)) from semiSMul (symmAdd h) m)
  exact semiSMul h2 n
end AddGroup
section Action
variable {M:Type u} {A:Type v}
theorem smulIter [Monoid M] [MulAction M A] (a:M) (n:Nat) (x:A) : (a•·)^[n] x=a^n•x := by
  apply propagate (fun k=>∀ x:A,(a•·)^[k] x=a^k•x) _ _ n x
  · intro x;rw [Function.iterate_zero,id,pow_zero,one_smul]
  · intro k h x;rw [Function.iterate_succ_apply,h,pow_succ,smul_smul]
theorem vaddIter [AddMonoid M] [AddAction M A] (a:M) (n:Nat) (x:A) : (a+ᵥ·)^[n] x=n•a+ᵥx := by
  apply propagate (fun k=>∀ x:A,(a+ᵥ·)^[k] x=k•a+ᵥx) _ _ n x
  · intro x;rw [Function.iterate_zero,id,zero_nsmul,zero_vadd]
  · intro k h x;rw [Function.iterate_succ_apply,h,succ_nsmul,vadd_vadd]
theorem smulPow [Monoid M] [Monoid A] [MulAction M A] [IsScalarTower M A A] [SMulCommClass M A A]
    (r:M) (x:A) : ∀ n:Nat,(r•x)^n=r^n•x^n := by
  intro n
  refine propagate (fun k=>(r•x)^k=r^k•x^k) ?_ ?_ n
  · rw [pow_zero,pow_zero,pow_zero,one_smul]
  · intro k h
    rw [pow_succ (r•x) k,h,pow_succ r k,pow_succ x k,smul_mul_smul_comm]
theorem smulZPow [Group M] [Group A] [MulAction M A] [SMulCommClass M A A] [IsScalarTower M A A]
    (g:M) (a:A) (n:Int) : (g•a)^n=g^n•a^n := by
  cases n with
  | ofNat n=>change (g•a)^(n:Int)=g^(n:Int)•a^(n:Int);rw [zpow_natCast,zpow_natCast,zpow_natCast,smulPow]
  | negSucc n=>rw [zpow_negSucc,zpow_negSucc,zpow_negSucc,smulPow,smul_inv]
end Action
end Peanlib.CloudConjReach
