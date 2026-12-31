import GroupPowerPort
import Mathlib.Algebra.Group.AddChar
namespace Peanlib.CloudCharacterPower
open Peanlib.CloudGroupPower Peanlib.CloudNatCastMapPrime
universe u v
theorem charNat {A:Type u} {M:Type v} [AddMonoid A] [Monoid M] (f:AddChar A M) (n:Nat) (x:A) :
    f.toFun (n•x)=f.toFun x^n := by
  refine propagate (fun k=>f.toFun (k•x)=f.toFun x^k) ?_ ?_ n
  · rw [zero_nsmul,pow_zero];exact f.map_zero_eq_one'
  · intro k ih;rw [succ_nsmul,f.map_add_eq_mul',ih,pow_succ]
private def charPower {A:Type u} {M:Type v} [AddMonoid A] [CommMonoid M] (f:AddChar A M) (n:Nat) : AddChar A M :=
  {toFun:=fun a=>f.toFun a^n
   map_zero_eq_one':=(congrArg (fun y:M=>y^n) f.map_zero_eq_one').trans (onePower n)
   map_add_eq_mul':=fun x y=>(congrArg (fun z:M=>z^n) (f.map_add_eq_mul' x y)).trans (commutativeProductPower _ _ n)}
theorem charPowApp {A:Type u} {M:Type v} [AddMonoid A] [CommMonoid M] (f:AddChar A M) (n:Nat) (a:A) :
    (charPower f n).toFun a=f.toFun a^n := rfl
theorem charSMulApp {A:Type u} {M:Type v} [AddMonoid A] [CommMonoid M] (f:AddChar A M) (n:Nat) (a:A) :
    (charPower f n).toFun a=f.toFun a^n := rfl
theorem charCoePow {A:Type u} {M:Type v} [AddMonoid A] [CommMonoid M] (f:AddChar A M) (n:Nat) :
    (charPower f n).toFun=(fun a=>f.toFun a^n) := rfl
theorem charCoeSMul {A:Type u} {M:Type v} [AddMonoid A] [CommMonoid M] (n:Nat) (f:AddChar A M) :
    (charPower f n).toFun=(fun a=>f.toFun a^n) := rfl
end Peanlib.CloudCharacterPower
