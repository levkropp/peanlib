import ArithMuInv
namespace Peanlib.ArithMuProduct
open Peanlib.ArithMuInv Peanlib.ArithMuRad Peanlib.ArithMu Peanlib.ArithExpansion
universe u

@[instance_reducible] def cleanAdditive {R:Type u} [CommGroup R] : AddCommGroup (Additive R) :=
  let d : DivInvMonoid R := Group.toDivInvMonoid (self:=inferInstance)
  let m : Monoid R := d.toMonoid
  { add := @Mul.mul R m.toMul
    add_assoc := fun a b c=>@mul_assoc R m.toSemigroup a b c
    zero := @One.one R m.toOne
    zero_add := fun a=>@one_mul R m.toMulOneClass a
    add_zero := fun a=>@mul_one R m.toMulOneClass a
    nsmul := @NPow.npow R m.toNPow
    nsmul_zero := fun a=>@Monoid.npow_zero R m a
    nsmul_succ := fun n a=>@Monoid.npow_succ R m n a
    neg := @Inv.inv R d.toInv
    sub := @Div.div R d.toDiv
    sub_eq_add_neg := fun a b=>@div_eq_mul_inv R d a b
    zsmul := @ZPow.zpow R d.toZPow
    zsmul_zero' := fun a=>@DivInvMonoid.zpow_zero' R d a
    zsmul_succ' := fun n a=>@DivInvMonoid.zpow_succ' R d n a
    zsmul_neg' := fun n a=>@DivInvMonoid.zpow_neg' R d n a
    neg_add_cancel := fun a=>@inv_mul_cancel R (inferInstance : Group R) a
    add_comm := fun a b=>@mul_comm R _ a b }
def P {R:Type u} [CommGroup R] (f:Nat→R) (n:Nat) := foldP f (divList n)
def K {R:Type u} [CommGroup R] (f:Nat→R) (n:Nat) := antiP (fun a b=>@ZPow.zpow R (DivInvMonoid.toZPow (self:=Group.toDivInvMonoid (self:=inferInstance))) (mu a) (f b)) (antiList n)

theorem prodInvLaw (scale:DvdScaleLaw) (unit:UnitQuotLaw) {R:Type u} [CommGroup R] {f g:Nat→R} :
    (∀ n>0,P f n=g n)↔∀ n>0,K g n=f n :=
  @inversionLaw scale unit (Additive R) (cleanAdditive (R:=R)) f g

theorem prodInvOnLaw (scale:DvdScaleLaw) (unit:UnitQuotLaw) {R:Type u} [CommGroup R] {f g:Nat→R}
    (s:Nat→Prop) (hs:∀ m n,m∣n→s n→s m) :
    (∀ n>0,s n→P f n=g n)↔∀ n>0,s n→K g n=f n :=
  @inversionOnLaw scale unit (Additive R) (cleanAdditive (R:=R)) f g s hs

theorem exactProdInv {R:Type u} [CommGroup R] {f g:Nat→R} :
    (∀ n>0,P f n=g n)↔∀ n>0,K g n=f n := prodInvLaw certDvdScale certUnitQuot

theorem exactProdInvOn {R:Type u} [CommGroup R] {f g:Nat→R}
    (s:Nat→Prop) (hs:∀ m n,m∣n→s n→s m) :
    (∀ n>0,s n→P f n=g n)↔∀ n>0,s n→K g n=f n := prodInvOnLaw certDvdScale certUnitQuot s hs
end Peanlib.ArithMuProduct
#print axioms Peanlib.ArithMuProduct.cleanAdditive
#print axioms Peanlib.ArithMuProduct.prodInvLaw
#print axioms Peanlib.ArithMuProduct.prodInvOnLaw

#print axioms Peanlib.ArithMuProduct.exactProdInv
#print axioms Peanlib.ArithMuProduct.exactProdInvOn

