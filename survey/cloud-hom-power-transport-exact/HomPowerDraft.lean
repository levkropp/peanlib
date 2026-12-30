import CastMapPrimePort
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic
namespace Peanlib.CloudHomPower
open Peanlib.CloudNatCastMapPrime
universe u v w
set_option maxHeartbeats 0
section Mul
variable {G:Type u} {H:Type v} {F:Type w} [FunLike F G H]
theorem mapNatPow [Monoid G] [Monoid H] [MonoidHomClass F G H]
    (f:F) (a:G) : ∀ n:Nat,f (a^n)=f a^n := by
  intro n
  refine propagate (fun k=>f (a^k)=f a^k) ?_ ?_ n
  · rw [pow_zero,pow_zero,map_one]
  · intro k h;rw [pow_succ,pow_succ,map_mul,h]
private theorem zNatPow {X:Type u} [DivInvMonoid X] (a:X) (n:Nat) : a^(n:Int)=a^n := by
  refine propagate (fun k=>a^(k:Int)=a^k) ?_ ?_ n
  · exact (DivInvMonoid.zpow_zero' a).trans (pow_zero a).symm
  · intro k h;exact (DivInvMonoid.zpow_succ' k a).trans ((congrArg (fun t=>t*a) h).trans (pow_succ a k).symm)
private theorem zNegPow {X:Type u} [DivInvMonoid X] (a:X) (n:Nat) : a^(Int.negSucc n)=(a^n.succ)⁻¹ :=
  (DivInvMonoid.zpow_neg' n a).trans (congrArg Inv.inv (zNatPow a n.succ))
theorem mapSignedPowGiven [DivInvMonoid G] [DivInvMonoid H] [MonoidHomClass F G H]
    (f:F) (hf:∀ x:G,f x⁻¹=(f x)⁻¹) (a:G) : ∀ n:Int,f (a^n)=f a^n := by
  intro n;cases n with
  | ofNat k=>
    change f (a^(k:Int)) = f a^(k:Int)
    rw [zNatPow a k,zNatPow (f a) k,mapNatPow f a k]
  | negSucc k=>rw [zNegPow,zNegPow,hf,mapNatPow f a k.succ]
private theorem mapInverseClean [g:Group G] [h:DivisionMonoid H] [MonoidHomClass F G H]
    (f:F) (a:G) : f (g.toDivInvMonoid.toInv.inv a)=h.toDivInvMonoid.toInv.inv (f a) := by
  letI : One G := g.toDivInvMonoid.toMonoid.toMulOneClass.toOne
  letI : One H := h.toDivInvMonoid.toMonoid.toMulOneClass.toOne
  letI : Inv G := g.toDivInvMonoid.toInv
  letI : Inv H := h.toDivInvMonoid.toInv
  have e := congrArg (fun y:G=>f y) (g.inv_mul_cancel a)
  rw [map_mul,map_one] at e
  have q := h.inv_eq_of_mul _ _ e
  have x := congrArg Inv.inv q
  rw [h.toInvolutiveInv.inv_inv] at x
  exact x
theorem mapSignedPow [g:Group G] [h:DivisionMonoid H] [MonoidHomClass F G H]
    (f:F) (a:G) (n:Int) : f (a^n)=f a^n :=
  mapSignedPowGiven f (mapInverseClean f) a n
end Mul
section Add
variable {G:Type u} {H:Type v} {F:Type w} [FunLike F G H]
theorem mapNatSMul [AddMonoid G] [AddMonoid H] [AddMonoidHomClass F G H]
    (f:F) (n:Nat) (a:G) : f (n•a)=n•f a := by
  refine propagate (fun k=>f (k•a)=k•f a) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul,map_zero]
  · intro k h;rw [succ_nsmul,succ_nsmul,map_add,h]
private theorem zNatSMul {X:Type u} [s:SubNegMonoid X] (a:X) (n:Nat) : (n:Int)•a=n•a := by
  refine propagate (fun k=>(k:Int)•a=k•a) ?_ ?_ n
  · exact (s.zsmul_zero' a).trans (zero_nsmul a).symm
  · intro k h;exact (s.zsmul_succ' k a).trans ((congrArg (fun t=>t+a) h).trans (succ_nsmul a k).symm)
private theorem zNegSMul {X:Type u} [s:SubNegMonoid X] (a:X) (n:Nat) : Int.negSucc n•a=-(n.succ•a) :=
  (s.zsmul_neg' n a).trans (congrArg Neg.neg (zNatSMul a n.succ))
theorem mapSignedSMulGiven [s:SubNegMonoid G] [t:SubNegMonoid H] [AddMonoidHomClass F G H]
    (f:F) (hf:∀ x:G,f (-x)=-f x) (a:G) : ∀ n:Int,f (n•a)=n•f a := by
  intro n;cases n with
  | ofNat k=>
    change f ((k:Int)•a) = (k:Int)•f a
    rw [zNatSMul a k,zNatSMul (f a) k,mapNatSMul f k a]
  | negSucc k=>rw [zNegSMul,zNegSMul,hf,mapNatSMul f k.succ a]
private theorem mapNegClean [g:AddGroup G] [h:SubtractionMonoid H] [AddMonoidHomClass F G H]
    (f:F) (a:G) : f (g.toSubNegMonoid.toNeg.neg a)=h.toSubNegMonoid.toNeg.neg (f a) := by
  letI : Zero G := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
  letI : Zero H := h.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
  letI : Neg G := g.toSubNegMonoid.toNeg
  letI : Neg H := h.toSubNegMonoid.toNeg
  have e := congrArg (fun y:G=>f y) (g.neg_add_cancel a)
  rw [map_add,map_zero] at e
  have q := h.neg_eq_of_add _ _ e
  have x := congrArg Neg.neg q
  rw [h.toInvolutiveNeg.neg_neg] at x
  exact x
theorem mapSignedSMul [g:AddGroup G] [h:SubtractionMonoid H] [AddMonoidHomClass F G H]
    (f:F) (n:Int) (a:G) : f (n•a)=n•f a :=
  mapSignedSMulGiven f (mapNegClean f) a n
end Add

section Bundled
variable {G:Type u} {H:Type v}
theorem homNatPow [Monoid G] [Monoid H] (f:G→*H) (a:G) (n:Nat) : f (a^n)=f a^n :=
  mapNatPow f a n
theorem homNatSMul [AddMonoid G] [AddMonoid H] (f:G→+H) (n:Nat) (a:G) : f (n•a)=n•f a :=
  mapNatSMul f n a
theorem homSignedPowGiven [DivInvMonoid G] [DivInvMonoid H] (f:G→*H)
    (hf:∀ x,f x⁻¹=(f x)⁻¹) (a:G) (n:Int) : f (a^n)=f a^n :=
  mapSignedPowGiven f hf a n
theorem homSignedSMulGiven [SubNegMonoid G] [SubNegMonoid H] (f:G→+H)
    (hf:∀ x,f (-x)=-f x) (n:Int) (a:G) : f (n•a)=n•f a :=
  mapSignedSMulGiven f hf a n
theorem homSignedPow [Group G] [DivisionMonoid H] (f:G→*H) (a:G) (n:Int) : f (a^n)=f a^n :=
  mapSignedPow f a n
theorem homSignedSMul [AddGroup G] [SubtractionMonoid H] (f:G→+H) (n:Int) (a:G) : f (n•a)=n•f a :=
  mapSignedSMul f n a
end Bundled

private theorem iterateStep {X:Type u} (f:X→X) (n:Nat) (x:X) :
    f^[n.succ] x=f (f^[n] x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>exact ih (f x)
section Iterate
variable {M:Type u} {F:Type v}
theorem iterNatPow [Monoid M] [FunLike F M M] [MonoidHomClass F M M]
    (f:F) (n:Nat) (x:M) (k:Nat) : (⇑f)^[n] (x^k)=((⇑f)^[n] x)^k := by
  refine propagate (fun i=>(⇑f)^[i] (x^k)=((⇑f)^[i] x)^k) rfl ?_ n
  intro i h;rw [iterateStep,iterateStep,h,mapNatPow f _ k]
theorem iterNatSMul [AddMonoid M] [FunLike F M M] [AddMonoidHomClass F M M]
    (f:F) (n:Nat) (x:M) (k:Nat) : (⇑f)^[n] (k•x)=k•((⇑f)^[n] x) := by
  refine propagate (fun i=>(⇑f)^[i] (k•x)=k•((⇑f)^[i] x)) rfl ?_ n
  intro i h;rw [iterateStep,iterateStep,h,mapNatSMul f k]
theorem iterSignedPow [Group M] [FunLike F M M] [MonoidHomClass F M M]
    (f:F) (n:Nat) (x:M) (k:Int) : (⇑f)^[n] (x^k)=((⇑f)^[n] x)^k := by
  refine propagate (fun i=>(⇑f)^[i] (x^k)=((⇑f)^[i] x)^k) rfl ?_ n
  intro i h;rw [iterateStep,iterateStep,h,mapSignedPow f _ k]
theorem iterSignedSMul [AddGroup M] [FunLike F M M] [AddMonoidHomClass F M M]
    (f:F) (n:Nat) (x:M) (k:Int) : (⇑f)^[n] (k•x)=k•((⇑f)^[n] x) := by
  refine propagate (fun i=>(⇑f)^[i] (k•x)=k•((⇑f)^[i] x)) rfl ?_ n
  intro i h;rw [iterateStep,iterateStep,h,mapSignedSMul f k]
end Iterate
end Peanlib.CloudHomPower
