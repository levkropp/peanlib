import NatCountExtra
import Mathlib.Data.List.TakeDrop
namespace Peanlib.ListSliceShape
open Peanlib.NatCountExtra
abbrev keep (i j k:Nat) : Prop := k<i ∨ i+j≤k
theorem tailShift (j k:Nat) : j+1≤k+1 ↔ j≤k := ⟨Nat.le_of_succ_le_succ,Nat.succ_le_succ⟩
theorem sliceShift (i j k:Nat) : keep (i+1) j (k+1) ↔ keep i j k := by
  have e : i+1+j=(i+j)+1 := Nat.succ_add i j
  constructor
  · intro h
    cases h with
    | inl h => exact Or.inl (Nat.lt_of_succ_lt_succ h)
    | inr h =>
      change i+1+j≤k+1 at h
      rw [e] at h
      exact Or.inr (Nat.le_of_succ_le_succ h)
  · intro h
    cases h with
    | inl h => exact Or.inl (Nat.succ_lt_succ h)
    | inr h =>
      apply Or.inr
      change i+1+j≤k+1
      rw [e]
      exact Nat.succ_le_succ h
theorem zeroShift (j k:Nat) : keep 0 j k ↔ j≤k := by
  constructor
  · intro h
    cases h with
    | inl h => exact False.elim (Nat.not_succ_le_zero _ h)
    | inr h => exact (Nat.zero_add j) ▸ h
  · intro h
    exact Or.inr ((Nat.zero_add j).symm ▸ h)
theorem dropShape (cert:Cert) {α:Type u} (l:List α) (j:Nat) :
    (l.drop j).length=Nat.count (fun k=>j≤k) l.length := by
  induction l generalizing j with
  | nil => cases j <;> rfl
  | cons a l ih =>
    cases j with
    | zero => exact ((full cert (fun k=>0≤k) (l.length+1)).mpr (fun k _=>Nat.zero_le k)).symm
    | succ j =>
      change (l.drop j).length=Nat.count (fun k=>j+1≤k) (l.length+1)
      rw [ih,succHead cert]
      have e := congrCount (fun k=>j+1≤k+1) (fun k=>j≤k) l.length (fun k _=>tailShift j k)
      have z : (if j+1≤0 then 1 else 0)=0 := rfl
      rw [e,z]
      rfl
theorem sliceShape (cert:Cert) {α:Type u} (l:List α) (i j:Nat) :
    (l.dropSlice i j).length=Nat.count (keep i j) l.length := by
  induction l generalizing i with
  | nil => cases i <;> cases j <;> rfl
  | cons a l ih =>
    cases i with
    | zero =>
      change ((a::l).drop j).length=Nat.count (keep 0 j) (l.length+1)
      exact (dropShape cert (a::l) j).trans (congrCount (keep 0 j) (fun k=>j≤k) (l.length+1) (fun k _=>zeroShift j k)).symm
    | succ i =>
      change (l.dropSlice i j).length+1=Nat.count (keep (i+1) j) (l.length+1)
      rw [ih,succHead cert]
      have e := congrCount (fun k=>keep (i+1) j (k+1)) (keep i j) l.length (fun k _=>sliceShift i j k)
      rw [e,if_pos (Or.inl (Nat.zero_lt_succ i):keep (i+1) j 0)]
theorem sliceLt (cert:Cert) {α:Type u} (i j:Nat) (hj:0<j) (l:List α) (hi:i<l.length) :
    (l.dropSlice i j).length<l.length := by
  rw [sliceShape cert]
  have h := compare cert (keep i j) (fun _=>True) l.length (fun _ _ _=>True.intro)
  have le : Nat.count (keep i j) l.length≤l.length := Eq.mp (congrArg (fun z=>Nat.count (keep i j) l.length≤z) (countTrue cert l.length)) h
  apply Nat.lt_of_le_of_ne le
  intro eq
  have atI := ((full cert (keep i j) l.length).mp eq) i hi
  cases atI with
  | inl h => exact Nat.lt_irrefl i h
  | inr h =>
    have h' := Nat.add_lt_add_left hj i
    have h'' : i<i+j := (Nat.add_zero i) ▸ h'
    exact Nat.not_lt_of_ge h h''
end Peanlib.ListSliceShape
#print axioms Peanlib.ListSliceShape.tailShift
#print axioms Peanlib.ListSliceShape.sliceShift
#print axioms Peanlib.ListSliceShape.zeroShift
#print axioms Peanlib.ListSliceShape.dropShape
#print axioms Peanlib.ListSliceShape.sliceShape
#print axioms Peanlib.ListSliceShape.sliceLt
