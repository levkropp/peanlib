import CastMapPrimePort
import Mathlib.Algebra.Regular.SMul
namespace Peanlib.CloudRegularScalarPower
open Peanlib.CloudNatCastMapPrime
universe u v
variable {R:Type u} {M:Type v} {a:R}
section Monoid
variable [Monoid R] [MulAction R M]
private theorem oneReg : IsSMulRegular M (1:R) := by
  intro x y h
  change (1:R) • x = (1:R) • y at h
  exact (one_smul R x).symm.trans (h.trans (one_smul R y))
private theorem mulReg {a b:R} (ha:IsSMulRegular M a) (hb:IsSMulRegular M b) : IsSMulRegular M (a*b) := by
  intro x y h
  exact hb (ha ((mul_smul a b x).symm.trans (h.trans (mul_smul a b y))))
private theorem rightReg {a b:R} (h:IsSMulRegular M (a*b)) : IsSMulRegular M b := by
  intro x y he
  exact h ((mul_smul a b x).trans ((congrArg (fun z:M=>a•z) he).trans (mul_smul a b y).symm))
theorem regPower (n:Nat) (ra:IsSMulRegular M a) : IsSMulRegular M (a^n) := by
  refine propagate (fun k=>IsSMulRegular M (a^k)) ?_ ?_ n
  · rw [pow_zero];exact oneReg
  · intro k hk;rw [pow_succ];exact mulReg hk ra
theorem regPowerIff {n:Nat} (n0:0<n) : IsSMulRegular M (a^n) ↔ IsSMulRegular M a := by
  constructor
  · cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ n0)
    | succ n => intro h;rw [pow_succ] at h;exact rightReg h
  · exact regPower n
end Monoid
#print axioms regPower
#print axioms regPowerIff
end Peanlib.CloudRegularScalarPower
namespace Peanlib.CloudRegularScalarPower
open Peanlib.CloudNatCastMapPrime
universe v
section Signed
variable {M:Type v} [g:SubtractionMonoid M]
local instance (priority:=4000) cleanNeg : Neg M := g.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanZsmul : ZSMul M := g.toSubNegMonoid.toZSMul
local instance (priority:=4000) cleanSMul : SMul Int M := ZSMul.toSMul
private theorem zNatScalar (a:M) (n:Nat) : (n:Int)•a=n•a := by
  refine propagate (fun k=>(k:Int)•a=k•a) ?_ ?_ n
  · exact (g.toSubNegMonoid.zsmul_zero' a).trans (zero_nsmul a).symm
  · intro k ih
    exact (g.toSubNegMonoid.zsmul_succ' k a).trans ((congrArg (fun t=>t+a) ih).trans (succ_nsmul a k).symm)
private theorem zNegScalar (a:M) (n:Nat) : Int.negSucc n•a=-(n.succ•a) :=
  (g.toSubNegMonoid.zsmul_neg' n a).trans (congrArg Neg.neg (zNatScalar a n.succ))
theorem natAbsReg {n:Int} : IsSMulRegular M n.natAbs ↔ IsSMulRegular M n := by
  cases n with
  | ofNat k =>
    constructor
    · intro h x y e
      apply h
      change k•x=k•y
      exact (zNatScalar x k).symm.trans (e.trans (zNatScalar y k))
    · intro h x y e
      apply h
      change (k:Int)•x=(k:Int)•y
      exact (zNatScalar x k).trans (e.trans (zNatScalar y k).symm)
  | negSucc k =>
    constructor
    · intro h x y e
      apply h
      change k.succ•x=k.succ•y
      have q : -(k.succ•x)=-(k.succ•y) := (zNegScalar x k).symm.trans (e.trans (zNegScalar y k))
      exact (neg_neg (k.succ•x)).symm.trans ((congrArg Neg.neg q).trans (neg_neg (k.succ•y)))
    · intro h x y e
      apply h
      change Int.negSucc k•x=Int.negSucc k•y
      exact (zNegScalar x k).trans ((congrArg Neg.neg e).trans (zNegScalar y k).symm)
end Signed
#print axioms natAbsReg
end Peanlib.CloudRegularScalarPower
