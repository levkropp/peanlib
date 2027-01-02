import FiniteSigmaPort
import Mathlib.Data.Finite.Vector
namespace Peanlib.CloudFiniteListVector
open Peanlib.CloudFiniteSigma
universe u v
private theorem succNeZero (n:Nat) : n.succ≠0 := by intro h; cases h
private theorem transportFinite {A:Sort u} {B:Sort v} (h:Finite A) (e:B≃A) : Finite B := by
  cases h with
  | @intro m f =>
    exact ⟨⟨fun x=>f.toFun (e.toFun x),fun i=>e.invFun (f.invFun i),
      fun x=>(congrArg e.invFun (f.left_inv (e.toFun x))).trans (e.left_inv x),
      fun i=>(congrArg f.toFun (e.right_inv (f.invFun i))).trans (f.right_inv i)⟩⟩
private def vecZero (A:Type u) : List.Vector A 0 ≃ Fin 1 where
  toFun _ := ⟨0,Nat.succ_pos 0⟩
  invFun _ := ⟨[],rfl⟩
  left_inv := by
    intro ⟨l,h⟩
    cases l with
    | nil => rfl
    | cons a t => exact False.elim (succNeZero _ h)
  right_inv := by
    intro i
    exact Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
private def splitVec {A:Type u} {n:Nat} : List.Vector A (n+1) ≃ (Σ _ : A,List.Vector A n) where
  toFun x :=
    match x with
    | ⟨[],h⟩ => False.elim (succNeZero n h.symm)
    | ⟨a::t,h⟩ => ⟨a,⟨t,Nat.succ.inj h⟩⟩
  invFun x := ⟨x.fst::x.snd.val,congrArg Nat.succ x.snd.property⟩
  left_inv := by
    intro ⟨l,h⟩
    cases l with
    | nil=>exact False.elim (succNeZero n h.symm)
    | cons a t=>rfl
  right_inv := by intro ⟨a,⟨t,h⟩⟩;rfl
theorem finiteVector {A:Type u} [h:Finite A] {n:Nat} : Finite (List.Vector A n) := by
  induction n with
  | zero=>exact ⟨vecZero A⟩
  | succ n ih=>
    exact transportFinite (@finiteDependentSigma A (fun _=>List.Vector A n) h (fun _=>ih)) splitVec
#print axioms transportFinite
#print axioms vecZero
#print axioms splitVec
#print axioms finiteVector
end Peanlib.CloudFiniteListVector
