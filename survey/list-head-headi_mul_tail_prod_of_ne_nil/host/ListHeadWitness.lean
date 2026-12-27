-- DRAFT: complete supplied-structure original signatures; PA finite head existence.
import CanonicalSupport
import Mathlib.Algebra.BigOperators.Group.List.Basic
open Peanlib.ScopeListSum Peanlib.MatrixDotFinite
namespace Peanlib.ListHeadWitness
universe u
set_option maxHeartbeats 0
abbrev C:=Replay.exportedNegative
section Mul
variable {M:Type u} [Monoid M]
theorem exact_length_pos_of_prod_ne_one (L:List M)(h:L.prod≠1):0<L.length :=
  basicLengthPosPA (zeroC C) L (fun e=>h (congrArg List.prod e))
theorem exact_length_pos_of_one_lt_prod [Preorder M](L:List M)(h:1<L.prod):0<L.length :=
  exact_length_pos_of_prod_ne_one L (fun e=>lt_irrefl (1:M) (e ▸ h))
theorem exact_length_pos_of_prod_lt_one [Preorder M](L:List M)(h:L.prod<1):0<L.length :=
  exact_length_pos_of_prod_ne_one L (fun e=>lt_irrefl (1:M) (e ▸ h))
theorem exact_getElem?_zero_mul_tail_prod (l:List M):(l.rotGetOpt 0).getD 1*l.tail.prod=l.prod := by
  cases l with
  | nil=>exact one_mul 1
  | cons a l=>
    have h:=basicLengthPosPA (zeroC C) (a::l) (fun e=>nomatch e)
    rw [rotGetSome (a::l) 0 h]
    rfl
theorem exact_headI_mul_tail_prod_of_ne_nil [Inhabited M](l:List M)(h:l≠[]):l.headD default*l.tail.prod=l.prod := by
  have hp:=basicLengthPosPA (zeroC C) l h
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero 0 hp)
  | cons a l=>rfl
end Mul
section Add
variable {M:Type u} [AddMonoid M]
theorem exact_length_pos_of_sum_ne_zero (L:List M)(h:L.sum≠0):0<L.length :=
  basicLengthPosPA (zeroC C) L (fun e=>h (congrArg List.sum e))
theorem exact_length_pos_of_sum_neg [Preorder M](L:List M)(h:L.sum<0):0<L.length :=
  exact_length_pos_of_sum_ne_zero L (fun e=>lt_irrefl (0:M) (e ▸ h))
theorem exact_getElem?_zero_add_tail_sum (l:List M):(l.rotGetOpt 0).getD 0+l.tail.sum=l.sum := by
  cases l with
  | nil=>exact zero_add 0
  | cons a l=>
    have h:=basicLengthPosPA (zeroC C) (a::l) (fun e=>nomatch e)
    rw [rotGetSome (a::l) 0 h]
    rfl
theorem exact_headI_add_tail_sum_of_ne_nil [Inhabited M](l:List M)(h:l≠[]):l.headD default+l.tail.sum=l.sum := by
  have hp:=basicLengthPosPA (zeroC C) l h
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero 0 hp)
  | cons a l=>rfl
end Add
end Peanlib.ListHeadWitness
