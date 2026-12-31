import GroupPowerPort
import Mathlib.Algebra.Group.Hom.Instances
namespace Peanlib.CloudPointHomPower
open Peanlib.CloudGroupPower Peanlib.CloudNatCastMapPrime
universe u v
private theorem zeroScalar {G:Type v} [AddMonoid G] (n:Nat) : n•(0:G)=0 := by
  refine propagate (fun k=>k•(0:G)=0) ?_ ?_ n
  · rw [zero_nsmul]
  · intro k h;rw [succ_nsmul,h,add_zero]
private def oneHomPow {M:Type u} {N:Type v} [One M] [Monoid N] (f:OneHom M N) (n:Nat) : OneHom M N :=
  ⟨fun x=>f.toFun x^n,(congrArg (fun x:N=>x^n) f.map_one').trans (onePower n)⟩
private def monHomPow {M:Type u} {N:Type v} [MulOneClass M] [CommMonoid N] (f:M→*N) (n:Nat) : M→*N :=
  {toFun:=fun x=>f.toFun x^n
   map_one':=(congrArg (fun x:N=>x^n) f.map_one').trans (onePower n)
   map_mul':=fun x y=>(congrArg (fun z:N=>z^n) (f.map_mul' x y)).trans (commutativeProductPower (f.toFun x) (f.toFun y) n)}
private def zeroHomSMul {M:Type u} {N:Type v} [Zero M] [AddMonoid N] (f:ZeroHom M N) (n:Nat) : ZeroHom M N :=
  ⟨fun x=>n•f.toFun x,(congrArg (fun x:N=>n•x) f.map_zero').trans (zeroScalar n)⟩
private def addHomSMul {M:Type u} {N:Type v} [AddZeroClass M] [AddCommMonoid N] (f:M→+N) (n:Nat) : M→+N :=
  {toFun:=fun x=>n•f.toFun x
   map_zero':=(congrArg (fun x:N=>n•x) f.map_zero').trans (zeroScalar n)
   map_add':=fun x y=>(congrArg (fun z:N=>n•z) (f.map_add' x y)).trans (addCommuteSumScalar (show AddCommute (f.toFun x) (f.toFun y) from add_comm _ _) n)}
theorem onePowApp {M:Type u} {N:Type v} [One M] [Monoid N] (f:OneHom M N) (n:Nat) (x:M) :
    (oneHomPow f n).toFun x = f.toFun x^n := rfl
theorem monoPowApp {M:Type u} {N:Type v} [MulOneClass M] [CommMonoid N] (f:M→*N) (n:Nat) (x:M) :
    (monHomPow f n).toFun x = f.toFun x^n := rfl
theorem zeroSMulApp {M:Type u} {N:Type v} [Zero M] [AddMonoid N] (f:ZeroHom M N) (n:Nat) (x:M) :
    (zeroHomSMul f n).toFun x = n•f.toFun x := rfl
theorem addSMulApp {M:Type u} {N:Type v} [AddZeroClass M] [AddCommMonoid N] (f:M→+N) (n:Nat) (x:M) :
    (addHomSMul f n).toFun x = n•f.toFun x := rfl
end Peanlib.CloudPointHomPower
