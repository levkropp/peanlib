import IntCastArithmeticPort
import Mathlib.Algebra.AddConstMap.Basic
namespace Peanlib.CloudAddConst
open Peanlib.CloudNatCastMapPrime Peanlib.CloudIntCastArithmetic
universe u v w
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
private theorem natOneCF {G:Type u} [AddMonoidWithOne G] (n:Nat) : n•(1:G)=(n:G) := by
  refine propagate (fun k=>k•(1:G)=(k:G)) ?_ ?_ n
  · rw [zero_nsmul,Nat.cast_zero]
  · intro k ih;rw [succ_nsmul,ih,Nat.cast_succ]
private theorem zNatCF {G:Type u} [g:AddGroup G] (n:Nat) (a:G) : (Int.ofNat n)•a=n•a := by
  refine propagate (fun k=>(Int.ofNat k)•a=k•a) ?_ ?_ n
  · change (Int.ofNat 0)•a=0•a
    exact (SubNegMonoid.zsmul_zero' a).trans (zero_nsmul a).symm
  · intro k ih
    calc
      (Int.ofNat k.succ)•a = (Int.ofNat k)•a+a := SubNegMonoid.zsmul_succ' k a
      _ = k•a+a := congrArg (fun z:G=>z+a) ih
      _ = k.succ•a := (AddMonoid.nsmul_succ k a).symm
local instance (priority:=4000) cleanNegWithOne {A:Type u} [g:AddGroupWithOne A] : Neg A := g.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanZeroWithOne {A:Type u} [g:AddGroupWithOne A] : Zero A := g.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toZero
private theorem zOneCF {G:Type u} [g:AddGroupWithOne G] (z:Int) : z•(1:G)=(z:G) := by
  cases z with
  | ofNat n => exact (zNatCF n 1).trans ((natOneCF n).trans (ofNatCF n).symm)
  | negSucc n =>
    rw [SubNegMonoid.zsmul_neg']
    change -((Int.ofNat n.succ)•(1:G))=((Int.negSucc n:Int):G)
    rw [zNatCF,natOneCF,negSuccCF]
variable {F:Type u} {G:Type v} {H:Type w} [FunLike F G H] {a:G} {b:H}
section Basic
variable [AddMonoid G] [AddMonoid H] [AddConstMapClass F G H a b]
theorem addNatSMul (f:F) (x:G) (n:Nat) : f (x+n•a)=f x+n•b := by
  refine propagate (fun k=>f (x+k•a)=f x+k•b) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul,add_zero,add_zero]
  · intro k ih
    rw [succ_nsmul,succ_nsmul,←add_assoc,AddConstMapClass.map_add_const,ih,add_assoc]
theorem nsmulConst (f:F) (n:Nat) : f (n•a)=f 0+n•b := by
  have h:=addNatSMul f 0 n
  rw [zero_add] at h;exact h
end Basic
section NatG
variable [AddMonoidWithOne G] [AddMonoid H] [AddConstMapClass F G H 1 b]
theorem addNat' (f:F) (x:G) (n:Nat) : f (x+(n:G))=f x+n•b := by
  rw [←natOneCF n]
  exact addNatSMul f x n
theorem addOfNat' (f:F) (x:G) (n:Nat) [n.AtLeastTwo] : f (x+OfNat.ofNat n)=f x+(OfNat.ofNat n:Nat)•b := addNat' f x n
theorem nat' (f:F) (n:Nat) : f (n:G)=f 0+n•b := by
  rw [←natOneCF n];exact nsmulConst f n
theorem ofNat' (f:F) (n:Nat) [n.AtLeastTwo] : f (OfNat.ofNat n)=f 0+(OfNat.ofNat n:Nat)•b := nat' f n
end NatG
section NatGH
variable [AddMonoidWithOne G] [AddMonoidWithOne H] [AddConstMapClass F G H 1 1]
theorem addNat (f:F) (x:G) (n:Nat) : f (x+(n:G))=f x+(n:H) := by rw [←natOneCF (G:=H) n];exact addNat' f x n
theorem addOfNat (f:F) (x:G) (n:Nat) [n.AtLeastTwo] : f (x+OfNat.ofNat n)=f x+OfNat.ofNat n := addNat f x n
theorem nat (f:F) (n:Nat) : f (n:G)=f 0+(n:H) := by rw [←natOneCF (G:=H) n];exact nat' f n
theorem ofNat (f:F) (n:Nat) [n.AtLeastTwo] : f (OfNat.ofNat n)=f 0+OfNat.ofNat n := nat f n
end NatGH
section NatComm
variable [AddCommMonoid G] [AddMonoid H] [AddConstMapClass F G H a b]
theorem nsmulAdd (f:F) (n:Nat) (x:G) : f (n•a+x)=f x+n•b := by rw [add_comm];exact addNatSMul f x n
end NatComm
section NatCommOneG
variable [AddCommMonoidWithOne G] [AddMonoid H] [AddConstMapClass F G H 1 b]
theorem natAdd' (f:F) (n:Nat) (x:G) : f ((n:G)+x)=f x+n•b := by
  rw [←natOneCF n];exact nsmulAdd f n x
theorem ofNatAdd' (f:F) (n:Nat) [n.AtLeastTwo] (x:G) : f (OfNat.ofNat n+x)=f x+OfNat.ofNat n•b := natAdd' f n x
end NatCommOneG
section NatCommOneGH
variable [AddCommMonoidWithOne G] [AddMonoidWithOne H] [AddConstMapClass F G H 1 1]
theorem natAdd (f:F) (n:Nat) (x:G) : f ((n:G)+x)=f x+(n:H) := by
  rw [←natOneCF (G:=H) n];exact natAdd' f n x
theorem ofNatAdd (f:F) (n:Nat) [n.AtLeastTwo] (x:G) : f (OfNat.ofNat n+x)=f x+OfNat.ofNat n := natAdd f n x
end NatCommOneGH
section Signed
variable [g:AddGroup G] [h:AddGroup H]
local instance (priority:=4000) gZero : Zero G := g.toAddMonoid.toAddZeroClass.toZero
local instance (priority:=4000) hZero : Zero H := h.toAddMonoid.toAddZeroClass.toZero
local instance (priority:=4000) gNeg : Neg G := g.toSubNegMonoid.toNeg
local instance (priority:=4000) gSub : Sub G := g.toSubNegMonoid.toSub
local instance (priority:=4000) gZSMul : ZSMul G := g.toSubNegMonoid.toZSMul
local instance (priority:=4000) hNeg : Neg H := h.toSubNegMonoid.toNeg
local instance (priority:=4000) hSub : Sub H := h.toSubNegMonoid.toSub
local instance (priority:=4000) hZSMul : ZSMul H := h.toSubNegMonoid.toZSMul
variable [AddConstMapClass F G H a b]
theorem subNatSMul (f:F) (x:G) (n:Nat) : f (x-n•a)=f x-n•b := by
  have e:=addNatSMul f (x-n•a) n
  rw [sub_add_cancel] at e
  rw [e,add_sub_cancel_right]
theorem subConst (f:F) (x:G) : f (x-a)=f x-b := by
  have e:=subNatSMul f x 1
  rw [one_nsmul,one_nsmul] at e;exact e
theorem addZSMul (f:F) (x:G) : ∀ n:Int,f (x+n•a)=f x+n•b := by
  intro n
  cases n with
  | ofNat n=>rw [zNatCF,zNatCF];exact addNatSMul f x n
  | negSucc n=>
    rw [SubNegMonoid.zsmul_neg',SubNegMonoid.zsmul_neg']
    change f (x+-((Int.ofNat n.succ)•a))=f x+-((Int.ofNat n.succ)•b)
    rw [zNatCF,zNatCF,←sub_eq_add_neg,←sub_eq_add_neg]
    exact subNatSMul f x n.succ
theorem zsmulConst (f:F) (n:Int) : f (n•a)=f 0+n•b := by
  have e:=addZSMul f 0 n
  rw [zero_add] at e;exact e
theorem subZSMul (f:F) (x:G) (n:Int) : f (x-n•a)=f x-n•b := by
  have e:=addZSMul f (x-n•a) n
  rw [sub_add_cancel] at e
  rw [e,add_sub_cancel_right]
end Signed
section SignedG
variable [g:AddGroupWithOne G] [h:AddGroup H]
local instance (priority:=4000) gSubG : Sub G := g.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=4000) hSubG : Sub H := h.toSubNegMonoid.toSub
local instance (priority:=4000) hZSMulG : ZSMul H := h.toSubNegMonoid.toZSMul
variable [AddConstMapClass F G H 1 b]
theorem subNat' (f:F) (x:G) (n:Nat) : f (x-(n:G))=f x-n•b := by rw [←natOneCF n];exact subNatSMul f x n
theorem subOfNat' (f:F) (x:G) (n:Nat) [n.AtLeastTwo] : f (x-OfNat.ofNat n)=f x-OfNat.ofNat n•b := subNat' f x n
theorem addInt' (f:F) (x:G) (n:Int) : f (x+(n:G))=f x+n•b := by rw [←zOneCF n];exact addZSMul f x n
theorem subInt' (f:F) (x:G) (n:Int) : f (x-(n:G))=f x-n•b := by rw [←zOneCF n];exact subZSMul f x n
end SignedG
section SignedGH
variable [g:AddGroupWithOne G] [h:AddGroupWithOne H]
local instance (priority:=4000) gSubGH : Sub G := g.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=4000) hSubGH : Sub H := h.toAddGroup.toSubNegMonoid.toSub
variable [AddConstMapClass F G H 1 1]
theorem addInt (f:F) (x:G) (n:Int) : f (x+(n:G))=f x+(n:H) := by rw [←zOneCF (G:=H) n];exact addInt' f x n
theorem subInt (f:F) (x:G) (n:Int) : f (x-(n:G))=f x-(n:H) := by rw [←zOneCF (G:=H) n];exact subInt' f x n
end SignedGH
section SignedComm
variable [g:AddCommGroup G] [h:AddGroup H]
local instance (priority:=4000) gZSMulC : ZSMul G := g.toAddGroup.toSubNegMonoid.toZSMul
local instance (priority:=4000) hZSMulC : ZSMul H := h.toSubNegMonoid.toZSMul
variable [AddConstMapClass F G H a b]
theorem zsmulAdd (f:F) (n:Int) (x:G) : f (n•a+x)=f x+n•b := by rw [add_comm];exact addZSMul f x n
end SignedComm
section SignedCommOneG
variable [g:AddCommGroupWithOne G] [h:AddGroup H]
local instance (priority:=4000) hZSMulCO : ZSMul H := h.toSubNegMonoid.toZSMul
variable [AddConstMapClass F G H 1 b]
theorem intAdd' (f:F) (n:Int) (x:G) : f ((n:G)+x)=f x+n•b := by rw [←zOneCF n];exact zsmulAdd f n x
end SignedCommOneG
section SignedCommOneGH
variable [AddCommGroupWithOne G] [AddGroupWithOne H] [AddConstMapClass F G H 1 1]
theorem intAdd (f:F) (n:Int) (x:G) : f ((n:G)+x)=f x+(n:H) := by rw [←zOneCF (G:=H) n];exact intAdd' f n x
end SignedCommOneGH
end Peanlib.CloudAddConst

#print axioms Peanlib.CloudAddConst.addNatSMul
#print axioms Peanlib.CloudAddConst.nsmulConst
#print axioms Peanlib.CloudAddConst.addNat'
#print axioms Peanlib.CloudAddConst.addOfNat'
#print axioms Peanlib.CloudAddConst.nat'
#print axioms Peanlib.CloudAddConst.ofNat'
#print axioms Peanlib.CloudAddConst.addNat
#print axioms Peanlib.CloudAddConst.addOfNat
#print axioms Peanlib.CloudAddConst.nat
#print axioms Peanlib.CloudAddConst.ofNat
#print axioms Peanlib.CloudAddConst.nsmulAdd
#print axioms Peanlib.CloudAddConst.natAdd'
#print axioms Peanlib.CloudAddConst.ofNatAdd'
#print axioms Peanlib.CloudAddConst.natAdd
#print axioms Peanlib.CloudAddConst.ofNatAdd
#print axioms Peanlib.CloudAddConst.subNatSMul
#print axioms Peanlib.CloudAddConst.subConst
#print axioms Peanlib.CloudAddConst.addZSMul
#print axioms Peanlib.CloudAddConst.zsmulConst
#print axioms Peanlib.CloudAddConst.subZSMul
#print axioms Peanlib.CloudAddConst.subNat'
#print axioms Peanlib.CloudAddConst.subOfNat'
#print axioms Peanlib.CloudAddConst.addInt'
#print axioms Peanlib.CloudAddConst.subInt'
#print axioms Peanlib.CloudAddConst.addInt
#print axioms Peanlib.CloudAddConst.subInt
#print axioms Peanlib.CloudAddConst.zsmulAdd
#print axioms Peanlib.CloudAddConst.intAdd'
#print axioms Peanlib.CloudAddConst.intAdd
