import IntCastArithmeticPort
import Mathlib.Algebra.Module.NatInt
namespace Peanlib.CloudModuleScalar
open Peanlib.CloudNatCastMapPrime Peanlib.CloudIntCastArithmetic
universe u v w t s
set_option linter.unusedSectionVars false
variable {R:Type u} {M:Type v}
private theorem natOneCF {G:Type u} [AddMonoidWithOne G] (n:Nat) : n•(1:G)=(n:G) := by
  refine propagate (fun k=>k•(1:G)=(k:G)) ?_ ?_ n
  · rw [zero_nsmul,Nat.cast_zero]
  · intro k ih;rw [succ_nsmul,ih,Nat.cast_succ]
private theorem zNatCF {G:Type u} [g:AddGroup G] (n:Nat) (a:G) : (Int.ofNat n)•a=n•a := by
  refine propagate (fun k=>(Int.ofNat k)•a=k•a) ?_ ?_ n
  · exact (SubNegMonoid.zsmul_zero' a).trans (zero_nsmul a).symm
  · intro k ih
    calc
      (Int.ofNat k.succ)•a = (Int.ofNat k)•a+a := SubNegMonoid.zsmul_succ' k a
      _ = k•a+a := congrArg (fun z:G=>z+a) ih
      _ = k.succ•a := (AddMonoid.nsmul_succ k a).symm
section Natural
variable [Semiring R] [AddCommMonoid M] [Module R M]
variable (R) in
theorem castNatSMul (n:Nat) (b:M) : (n:R)•b=n•b := by
  refine propagate (fun k=>(k:R)•b=k•b) ?_ ?_ n
  · rw [Nat.cast_zero,zero_smul,zero_nsmul]
  · intro k ih;rw [Nat.cast_succ,add_smul,one_smul,ih,succ_nsmul]
variable (R) in
theorem ofNatSMul (n:Nat) [n.AtLeastTwo] (b:M) :
    (OfNat.ofNat n:R)•b=(OfNat.ofNat n:Nat)•b := castNatSMul R n b
end Natural
private theorem mapNatCF {A:Type u} {B:Type v} [AddCommMonoid A] [AddCommMonoid B]
    {F:Type w} [FunLike F A B] [AddMonoidHomClass F A B] (f:F) (n:Nat) (a:A) :
    f (n•a)=n•f a := by
  refine propagate (fun k=>f (k•a)=k•f a) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul,map_zero]
  · intro k ih;rw [succ_nsmul,succ_nsmul,map_add,ih]
theorem mapNat {A:Type u} {B:Type v} [AddCommMonoid A] [AddCommMonoid B]
    {F:Type w} [FunLike F A B] [AddMonoidHomClass F A B] (f:F) (R:Type t) (S:Type s)
    [Semiring R] [Semiring S] [Module R A] [Module S B] (x:Nat) (a:A) :
    f ((x:R)•a)=(x:S)•f a := by
  rw [castNatSMul R,castNatSMul S];exact mapNatCF f x a
theorem natOne {R:Type u} [NonAssocSemiring R] (m:Nat) : m•(1:R)=(m:R) := natOneCF m
section Signed
variable [r:Ring R] [g:AddCommGroup M] [Module R M]
local instance (priority:=4000) cleanNegR : Neg R := r.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanNegM : Neg M := g.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=3000) cleanSubNegZeroR : SubNegZeroMonoid R where
  toSubNegMonoid := r.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := r.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
local instance (priority:=3000) cleanSubNegZeroM : SubNegZeroMonoid M where
  toSubNegMonoid := g.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
private theorem scalarNeg (a:R) (b:M) : (-a)•b= -(a•b) := by
  have h:(-a)•b+a•b=0 := by rw [←add_smul,neg_add_cancel,zero_smul]
  calc
    (-a)•b = ((-a)•b+a•b)+ -(a•b) := by rw [add_assoc,add_neg_cancel,add_zero]
    _ = -(a•b) := by rw [h,zero_add]
variable (R) in
theorem castIntSMul (n:Int) (b:M) : (n:R)•b=n•b := by
  cases n with
  | ofNat k => rw [ofNatCF,zNatCF,castNatSMul]
  | negSucc k =>
    rw [negSuccCF,SubNegMonoid.zsmul_neg']
    change (-((k.succ:Nat):R))•b= -((Int.ofNat k.succ)•b)
    rw [scalarNeg,zNatCF,castNatSMul]
end Signed
section MapSigned
variable {A:Type u} {B:Type v} [aG:AddCommGroup A] [bG:AddCommGroup B]
variable {F:Type w} [FunLike F A B] [AddMonoidHomClass F A B]
local instance (priority:=4000) cleanNegA : Neg A := aG.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanNegB : Neg B := bG.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=3000) cleanSubNegZeroA : SubNegZeroMonoid A where
  toSubNegMonoid := aG.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := aG.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
local instance (priority:=3000) cleanSubNegZeroB : SubNegZeroMonoid B where
  toSubNegMonoid := bG.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := bG.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
private theorem mapNegCF (f:F) (a:A) : f (-a)= -(f a) := by
  have h:f (-a)+f a=0 := by rw [←map_add,neg_add_cancel,map_zero]
  calc
    f (-a)= (f (-a)+f a)+ -(f a) := by rw [add_assoc,add_neg_cancel,add_zero]
    _= -(f a) := by rw [h,zero_add]
private theorem mapIntCF (f:F) (n:Int) (a:A) : f (n•a)=n•f a := by
  cases n with
  | ofNat k => rw [zNatCF,zNatCF,mapNatCF]
  | negSucc k =>
    rw [SubNegMonoid.zsmul_neg',SubNegMonoid.zsmul_neg',mapNegCF]
    change -(f ((Int.ofNat k.succ)•a))= -((Int.ofNat k.succ)•f a)
    rw [zNatCF,zNatCF,mapNatCF]
theorem mapInt (f:F) (R:Type t) (S:Type s)
    [Ring R] [Ring S] [Module R A] [Module S B] (x:Int) (a:A) :
    f ((x:R)•a)=(x:S)•f a := by
  rw [castIntSMul R,castIntSMul S];exact mapIntCF f x a
end MapSigned
section IntOne
variable {R:Type u} [r:NonAssocRing R]
local instance (priority:=4000) cleanNegOne : Neg R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
theorem intOne (m:Int) : m•(1:R)=(m:R) := by
  cases m with
  | ofNat k => exact (zNatCF k 1).trans ((natOneCF k).trans (ofNatCF k).symm)
  | negSucc k =>
    rw [SubNegMonoid.zsmul_neg']
    change -((Int.ofNat k.succ)•(1:R))=((Int.negSucc k:Int):R)
    rw [zNatCF,natOneCF,negSuccCF]
end IntOne
theorem charZero {R:Type u} (M:Type v) [Semiring R] [AddCommMonoidWithOne M] [c:CharZero M] [Module R M] :
    CharZero R := by
  refine ⟨fun m n h=>c.cast_injective ?_⟩
  rw [←natOneCF m,←natOneCF n,←castNatSMul R,←castNatSMul R,h]
end Peanlib.CloudModuleScalar
