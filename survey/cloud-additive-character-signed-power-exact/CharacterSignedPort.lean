import CharacterPowerPort
namespace Peanlib.CloudCharacterSigned
open Peanlib.CloudGroupPower Peanlib.CloudNatCastMapPrime Peanlib.CloudCharacterPower
universe u v
variable {A:Type u} {M:Type v}
set_option linter.unusedSectionVars false
section Signed
variable [g:AddGroup A] [d:DivisionMonoid M]
local instance (priority:=4000) cleanNeg : Neg A := g.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanInv : Inv M := d.toDivInvMonoid.toInv
local instance (priority:=4000) cleanMonoid : Monoid M := d.toDivInvMonoid.toMonoid
local instance (priority:=4000) cleanOne : One M := d.toDivInvMonoid.toMonoid.toMulOneClass.toOne
local instance (priority:=4000) cleanMul : Mul M := d.toDivInvMonoid.toMonoid.toMulOneClass.toMul
private theorem charNeg (f:AddChar A M) (a:A) : f.toFun (-a)=(f.toFun a)⁻¹ := by
  apply Eq.symm
  apply d.inv_eq_of_mul
  rw [←f.map_add_eq_mul',add_neg_cancel,f.map_zero_eq_one']
theorem charInt (f:AddChar A M) (n:Int) (a:A) : f.toFun (n•a)=f.toFun a^n := by
  cases n with
  | ofNat k =>
    change f.toFun (((k:Nat):Int) • a)=f.toFun a^((k:Nat):Int)
    rw [natCastScalar,natCastZPower];exact charNat f k a
  | negSucc k =>
    rw [SubNegMonoid.zsmul_neg',negSuccZPower]
    change f.toFun (-((Int.ofNat k.succ)•a))=(f.toFun a^k.succ)⁻¹
    rw [charNeg]
    change (f.toFun (((k.succ:Nat):Int)•a))⁻¹=(f.toFun a^k.succ)⁻¹
    rw [natCastScalar,charNat]
private theorem invPower (b:M)(n:Nat): (b⁻¹)^n=(b^n)⁻¹ := by
  refine propagate (fun n=>(b⁻¹)^n=(b^n)⁻¹) ?_ ?_ n
  · rw [pow_zero,pow_zero]
    exact (d.inv_eq_of_mul 1 1 (mul_one 1)).symm
  · intro k ih
    rw [leftSucc (b⁻¹) k,ih,pow_succ,d.mul_inv_rev]
end Signed
section CharPower
variable [g:AddCommGroup A] [d:DivisionCommMonoid M]
local instance (priority:=4000) cleanNeg' : Neg A := g.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanInv' : Inv M := d.toDivisionMonoid.toDivInvMonoid.toInv
local instance (priority:=4000) cleanMonoid' : Monoid M := d.toDivisionMonoid.toDivInvMonoid.toMonoid
local instance (priority:=4000) cleanOne' : One M := d.toDivisionMonoid.toDivInvMonoid.toMonoid.toMulOneClass.toOne
local instance (priority:=4000) cleanMul' : Mul M := d.toDivisionMonoid.toDivInvMonoid.toMonoid.toMulOneClass.toMul
local instance (priority:=3000) cleanSubNegZero : SubNegZeroMonoid A where
  toSubNegMonoid := g.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
@[instance_reducible] private def charOne : One (AddChar A M) := ⟨{
  toFun :=fun _=>1
  map_zero_eq_one' :=rfl
  map_add_eq_mul' :=fun _ _=>(mul_one (1:M)).symm }⟩
@[instance_reducible] private def charMul : Mul (AddChar A M) := ⟨fun f h=>{
  toFun :=fun a=>f.toFun a*h.toFun a
  map_zero_eq_one' :=by rw [f.map_zero_eq_one',h.map_zero_eq_one',mul_one]
  map_add_eq_mul' :=fun a b=>by
    rw [f.map_add_eq_mul',h.map_add_eq_mul']
    calc
      (f.toFun a*f.toFun b)*(h.toFun a*h.toFun b)=
        f.toFun a*(f.toFun b*h.toFun a)*h.toFun b:=by rw [mul_assoc,mul_assoc,←mul_assoc (f.toFun b)]
      _=f.toFun a*(h.toFun a*f.toFun b)*h.toFun b:=by rw [mul_comm (f.toFun b) (h.toFun a)]
      _=f.toFun a*((h.toFun a*f.toFun b)*h.toFun b):=mul_assoc _ _ _
      _=f.toFun a*(h.toFun a*(f.toFun b*h.toFun b)):=congrArg (f.toFun a*·) (mul_assoc _ _ _)
      _=(f.toFun a*h.toFun a)*(f.toFun b*h.toFun b):=(mul_assoc _ _ _).symm
  }⟩
private def charRec (f:AddChar A M) (n:Nat) : AddChar A M :=
  @npowRec (AddChar A M) charOne charMul n f
private theorem charRecVal (f:AddChar A M) (n:Nat) (a:A) :
    (charRec f n).toFun a=f.toFun a^n := by
  refine propagate (fun k=>(charRec f k).toFun a=f.toFun a^k) ?_ ?_ n
  · change (1:M)=f.toFun a^0;exact (pow_zero _).symm
  · intro k ih
    change (charRec f k).toFun a*f.toFun a=f.toFun a^(k+1)
    rw [ih,pow_succ]
private def charInv (f:AddChar A M) : AddChar A M where
  toFun := fun a=>f.toFun (-a)
  map_zero_eq_one' := by rw [neg_zero,f.map_zero_eq_one']
  map_add_eq_mul' := by
    intro a b
    rw [neg_add_rev,f.map_add_eq_mul',mul_comm]
private def charSigned (f:AddChar A M) : Int→AddChar A M
  | .ofNat k=>charRec f k
  | .negSucc k=>charInv (charRec f k.succ)
theorem charZPowApp (f:AddChar A M) (n:Int) (a:A) : (charSigned f n).toFun a=f.toFun a^n := by
  cases n with
  | ofNat k =>
    change (charRec f k).toFun a=f.toFun a^((k:Nat):Int)
    rw [charRecVal,natCastZPower]
  | negSucc k =>
    change (charRec f k.succ).toFun (-a)=f.toFun a^Int.negSucc k
    rw [charRecVal,charNeg,invPower,negSuccZPower]
theorem charZSMulApp (n:Int) (f:AddChar A M) (a:A) : (charSigned f n).toFun a=f.toFun a^n := charZPowApp f n a
end CharPower
section Ring
variable {R:Type u} [Ring R] [CommMonoid M]
private def charShift (f:AddChar R M) (r:R) : AddChar R M where
  toFun := fun a=>f.toFun (r*a)
  map_zero_eq_one' := by rw [mul_zero,f.map_zero_eq_one']
  map_add_eq_mul' := by intro x y;rw [mul_add,f.map_add_eq_mul']
private theorem natMul (n:Nat) (a:R) : n•a=(n:R)*a := by
  refine propagate (fun k=>k•a=(k:R)*a) ?_ ?_ n
  · rw [zero_nsmul,Nat.cast_zero,zero_mul]
  · intro k ih;rw [succ_nsmul,ih,Nat.cast_succ,add_mul,one_mul]
private theorem shiftNatCore (f:AddChar R M) (n:Nat) (x:R) : (charShift f (n:R)).toFun x=f.toFun x^n := by
  change f.toFun ((n:R)*x)=f.toFun x^n
  rw [←natMul];exact charNat f n x
end Ring
theorem shiftNat {R:Type u} {M:Type v} [Ring R] [CommMonoid M] (f:AddChar R M) (n:Nat) (x:R) :
    (charShift f (n:R)).toFun x=f.toFun x^n := shiftNatCore f n x
end Peanlib.CloudCharacterSigned
