import GroupPowerPort
import Mathlib.GroupTheory.OrderOfElement
namespace Peanlib.CloudSignedFixedAction
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower
universe u v
section Mul
variable {G:Type u} [g:Group G] {x y:G} {A:Type v} [MulAction G A]
local instance (priority:=4000) cleanD : DivInvMonoid G := g.toDivInvMonoid
local instance (priority:=4000) cleanM : Monoid G := cleanD.toMonoid
local instance (priority:=4000) cleanInv : Inv G := cleanD.toInv
local instance (priority:=4000) cleanZpow : ZPow G := cleanD.toZPow
private theorem fixedNat (y:G) (a:A) (hs:y•a=a) (n:Nat) : y^n•a=a := by
  refine propagate (fun k=>y^k•a=a) ?_ ?_ n
  · rw [pow_zero,one_smul]
  · intro k h;rw [pow_succ,mul_smul,hs,h]
private theorem fixedInv (y:G) (a:A) (hs:y•a=a) : y⁻¹•a=a := by
  calc y⁻¹•a=y⁻¹•(y•a):=congrArg (fun b:A=>y⁻¹•b) hs.symm
    _=(y⁻¹*y)•a:=(mul_smul _ _ _).symm
    _=a:=by rw [g.inv_mul_cancel,one_smul]
theorem fixedZ (y:G) (a:A) (hs:y•a=a) (n:Int) : y^n•a=a := by
  cases n with
  | ofNat k=>change y^(k:Int)•a=a;rw [natCastZPower];exact fixedNat y a hs k
  | negSucc k=>rw [negSuccZPower];exact fixedInv (y^(k+1)) a (fixedNat y a hs (k+1))
theorem fixedFromZpowers (hx:∃ k:Int,y^k=x) {a:A} (hs:y•a=a) : x•a=a := by
  obtain ⟨k,rfl⟩:=hx
  exact fixedZ y a hs k
end Mul
section Add
variable {G:Type u} [g:AddGroup G] {x y:G} {A:Type v} [AddAction G A]
local instance (priority:=4000) cleanSN : SubNegMonoid G := g.toSubNegMonoid
local instance (priority:=4000) cleanAM : AddMonoid G := cleanSN.toAddMonoid
local instance (priority:=4000) cleanNeg : Neg G := cleanSN.toNeg
private theorem fixedNatAdd (y:G) (a:A) (hs:y+ᵥa=a) (n:Nat) : n•y+ᵥa=a := by
  refine propagate (fun k=>k•y+ᵥa=a) ?_ ?_ n
  · rw [zero_nsmul,zero_vadd]
  · intro k h;rw [succ_nsmul,add_vadd,hs,h]
private theorem fixedNeg (y:G) (a:A) (hs:y+ᵥa=a) : -y+ᵥa=a := by
  calc -y+ᵥa= -y+ᵥ(y+ᵥa):=congrArg (fun b:A=> -y+ᵥb) hs.symm
    _=(-y+y)+ᵥa:=(add_vadd _ _ _).symm
    _=a:=by rw [g.neg_add_cancel,zero_vadd]
theorem fixedZAdd (y:G) (a:A) (hs:y+ᵥa=a) (n:Int) : n•y+ᵥa=a := by
  cases n with
  | ofNat k=>change (k:Int)•y+ᵥa=a;rw [natCastScalar];exact fixedNatAdd y a hs k
  | negSucc k=>rw [negSuccScalar];exact fixedNeg ((k+1)•y) a (fixedNatAdd y a hs (k+1))
theorem fixedFromZmultiples (hx:∃ k:Int,k•y=x) {a:A} (hs:y+ᵥa=a) : x+ᵥa=a := by
  obtain ⟨k,rfl⟩:=hx
  exact fixedZAdd y a hs k
end Add
end Peanlib.CloudSignedFixedAction
