-- Source-only pointwise laws with the existing checked finite pair graph.
-- Compile in its own directory; GroupedPort and Replay here are the exact
-- prod-pair-graph receipt modules, not the separate Nat cast root.
import GroupedPort
import Mathlib.Algebra.Group.Prod
namespace Peanlib.CloudProdGroupFinitePair
open Peanlib.ScopeProdPair
universe u v
variable {M:Type u} {N:Type v}
set_option maxHeartbeats 0
abbrev cert : Peanlib.SumBasicExact.Cert := Replay.exportedNegative

theorem oneMkMulOneMk [MulOneClass M] [Mul N] (a b:N) :
    ((1:M),a)*(1,b)=(1,a*b) :=
  pairFromComponentsPA cert _ _ (mul_one 1) rfl
theorem mkOneMulMkOne [Mul M] [MulOneClass N] (a b:M) :
    (a,(1:N))*(b,1)=(a*b,1) :=
  pairFromComponentsPA cert _ _ rfl (mul_one 1)
theorem fstMulSnd [MulOneClass M] [MulOneClass N] (p:M×N) :
    (p.1,1)*(1,p.2)=p :=
  pairFromComponentsPA cert _ _ (mul_one _) (one_mul _)
theorem zeroMkAddZeroMk [AddZeroClass M] [Add N] (a b:N) :
    ((0:M),a)+(0,b)=(0,a+b) :=
  pairFromComponentsPA cert _ _ (add_zero 0) rfl
theorem mkZeroAddMkZero [Add M] [AddZeroClass N] (a b:M) :
    (a,(0:N))+(b,0)=(a+b,0) :=
  pairFromComponentsPA cert _ _ rfl (add_zero 0)
theorem fstAddSnd [AddZeroClass M] [AddZeroClass N] (p:M×N) :
    (p.1,0)+(0,p.2)=p :=
  pairFromComponentsPA cert _ _ (add_zero _) (zero_add _)

theorem isMulCommutativeExact [Mul M] [Mul N] [IsMulCommutative M] [IsMulCommutative N] :
    IsMulCommutative (M×N) := by
  refine ⟨⟨?_⟩⟩
  intro x y
  exact pairFromComponentsPA cert _ _ (mul_comm' _ _) (mul_comm' _ _)

theorem isAddCommutativeExact [Add M] [Add N] [IsAddCommutative M] [IsAddCommutative N] :
    IsAddCommutative (M×N) := by
  refine ⟨⟨?_⟩⟩
  intro x y
  exact pairFromComponentsPA cert _ _ (add_comm' _ _) (add_comm' _ _)

theorem leftCancelMulExact [Mul M] [Mul N] [IsLeftCancelMul M] [IsLeftCancelMul N] :
    IsLeftCancelMul (M×N) := by
  constructor
  intro a x y h
  have h' := (pairEqPA cert _ _).mp h
  exact pairFromComponentsPA cert _ _ (mul_left_cancel h'.1) (mul_left_cancel h'.2)

theorem rightCancelMulExact [Mul M] [Mul N] [IsRightCancelMul M] [IsRightCancelMul N] :
    IsRightCancelMul (M×N) := by
  constructor
  intro a x y h
  have h' := (pairEqPA cert _ _).mp h
  exact pairFromComponentsPA cert _ _ (mul_right_cancel h'.1) (mul_right_cancel h'.2)

theorem cancelMulExact [Mul M] [Mul N] [IsCancelMul M] [IsCancelMul N] :
    IsCancelMul (M×N) where
  mul_left_cancel := @IsLeftCancelMul.mul_left_cancel _ _ leftCancelMulExact
  mul_right_cancel := @IsRightCancelMul.mul_right_cancel _ _ rightCancelMulExact

theorem leftCancelAddExact [Add M] [Add N] [IsLeftCancelAdd M] [IsLeftCancelAdd N] :
    IsLeftCancelAdd (M×N) := by
  constructor
  intro a x y h
  have h' := (pairEqPA cert _ _).mp h
  exact pairFromComponentsPA cert _ _ (add_left_cancel h'.1) (add_left_cancel h'.2)

theorem rightCancelAddExact [Add M] [Add N] [IsRightCancelAdd M] [IsRightCancelAdd N] :
    IsRightCancelAdd (M×N) := by
  constructor
  intro a x y h
  have h' := (pairEqPA cert _ _).mp h
  exact pairFromComponentsPA cert _ _ (add_right_cancel h'.1) (add_right_cancel h'.2)

theorem cancelAddExact [Add M] [Add N] [IsCancelAdd M] [IsCancelAdd N] :
    IsCancelAdd (M×N) where
  add_left_cancel := @IsLeftCancelAdd.add_left_cancel _ _ leftCancelAddExact
  add_right_cancel := @IsRightCancelAdd.add_right_cancel _ _ rightCancelAddExact

theorem semiconjProd [Mul M] [Mul N] {x y z:M×N}
    (hm:SemiconjBy x.1 y.1 z.1) (hn:SemiconjBy x.2 y.2 z.2) : SemiconjBy x y z :=
  pairFromComponentsPA cert _ _ hm hn
theorem semiconjProdIff [Mul M] [Mul N] {x y z:M×N} :
    SemiconjBy x y z ↔ SemiconjBy x.1 y.1 z.1 ∧ SemiconjBy x.2 y.2 z.2 :=
  pairEqPA cert _ _
theorem commuteProd [Mul M] [Mul N] {x y:M×N}
    (hm:Commute x.1 y.1) (hn:Commute x.2 y.2) : Commute x y :=
  semiconjProd hm hn
theorem commuteProdIff [Mul M] [Mul N] {x y:M×N} :
    Commute x y ↔ Commute x.1 y.1 ∧ Commute x.2 y.2 :=
  pairEqPA cert _ _
theorem addSemiconjProdIff [Add M] [Add N] {x y z:M×N} :
    AddSemiconjBy x y z ↔ AddSemiconjBy x.1 y.1 z.1 ∧ AddSemiconjBy x.2 y.2 z.2 :=
  pairEqPA cert _ _
theorem addCommuteProdIff [Add M] [Add N] {x y:M×N} :
    AddCommute x y ↔ AddCommute x.1 y.1 ∧ AddCommute x.2 y.2 :=
  pairEqPA cert _ _

theorem isUnitProdIff [Monoid M] [Monoid N] {x:M×N} :
    IsUnit x ↔ IsUnit x.1 ∧ IsUnit x.2 := by
  constructor
  · intro h;obtain ⟨u,hu⟩ := h
    subst x
    have a := (pairEqPA cert _ _).mp u.val_inv
    have b := (pairEqPA cert _ _).mp u.inv_val
    exact ⟨⟨⟨u.val.1,u.inv.1,a.1,b.1⟩,rfl⟩,⟨⟨u.val.2,u.inv.2,a.2,b.2⟩,rfl⟩⟩
  · intro h;obtain ⟨u,hu⟩ := h.1;obtain ⟨v,hv⟩ := h.2
    let w : Units (M×N) := ⟨(u.val,v.val),(u.inv,v.inv),
      pairFromComponentsPA cert _ _ u.val_inv v.val_inv,
      pairFromComponentsPA cert _ _ u.inv_val v.inv_val⟩
    exact ⟨w,pairFromComponentsPA cert _ _ hu hv⟩

theorem isAddUnitProdIff [AddMonoid M] [AddMonoid N] {x:M×N} :
    IsAddUnit x ↔ IsAddUnit x.1 ∧ IsAddUnit x.2 := by
  constructor
  · intro h;obtain ⟨u,hu⟩ := h
    subst x
    have a := (pairEqPA cert _ _).mp u.val_neg
    have b := (pairEqPA cert _ _).mp u.neg_val
    exact ⟨⟨⟨u.val.1,u.neg.1,a.1,b.1⟩,rfl⟩,⟨⟨u.val.2,u.neg.2,a.2,b.2⟩,rfl⟩⟩
  · intro h;obtain ⟨u,hu⟩ := h.1;obtain ⟨v,hv⟩ := h.2
    let w : AddUnits (M×N) := ⟨(u.val,v.val),(u.neg,v.neg),
      pairFromComponentsPA cert _ _ u.val_neg v.val_neg,
      pairFromComponentsPA cert _ _ u.neg_val v.neg_val⟩
    exact ⟨w,pairFromComponentsPA cert _ _ hu hv⟩
end Peanlib.CloudProdGroupFinitePair
