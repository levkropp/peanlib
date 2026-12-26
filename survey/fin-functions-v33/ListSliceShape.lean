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
theorem subZero {x y:Nat} (h:x≤y) : x-y=0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))
theorem undo (x z:Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a=>a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)
theorem readSub {x y z:Nat} (h:x+z=y) : z=y-x := (undo x z).symm.trans (congrArg (fun a=>a-x) h)
theorem minRight {x y:Nat} (h:y≤x) : min x y=y := by
  by_cases g:x≤y
  · exact (Nat.min_eq_left g).trans (Nat.le_antisymm g h)
  · exact if_neg g
theorem addSubAssoc {j r:Nat} (h:j≤r) (i:Nat) : i+(r-j)=i+r-j := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  have er := readSub e
  rw [←er]
  apply readSub
  exact (Nat.add_left_comm j i k).trans (congrArg (Nat.add i) e)
theorem tailCount (cert:Cert) (j n:Nat) : Nat.count (fun k=>j≤k) n=n-j := by
  by_cases h:j≤n
  · obtain ⟨r,e⟩ := Nat.le.dest h
    subst n
    rw [addCount cert,undo]
    have first := (empty cert (fun k=>j≤k) j).mpr (fun k hk hkj=>Nat.not_lt_of_ge hkj hk)
    have last := (full cert (fun k=>j≤j+k) r).mpr (fun k _=>Nat.le_add_right j k)
    rw [first,last]
    exact Nat.zero_add r
  · have hn : n≤j := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [subZero hn]
    apply (empty cert (fun k=>j≤k) n).mpr
    exact fun k hk hkj=>Nat.not_lt_of_ge (Nat.le_trans hn hkj) hk
theorem cancelLe (i a b:Nat) (h:i+a≤i+b) : a≤b := by
  induction i with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ i ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)
theorem afterPrefix (i j k:Nat) : keep i j (i+k)↔j≤k := by
  constructor
  · intro h
    cases h with
    | inl h => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right i k) h)
    | inr h => exact cancelLe i j k h
  · intro h
    exact Or.inr (Nat.add_le_add_left h i)
theorem sliceCount (cert:Cert) (i j n:Nat) : Nat.count (keep i j) n=n-min j (n-i) := by
  by_cases h:i≤n
  · obtain ⟨r,e⟩ := Nat.le.dest h
    subst n
    rw [addCount cert,undo]
    have first := (full cert (keep i j) i).mpr (fun k hk=>Or.inl hk)
    have shift := congrCount (fun k=>keep i j (i+k)) (fun k=>j≤k) r (fun k _=>afterPrefix i j k)
    rw [first,shift,tailCount cert]
    by_cases hj:j≤r
    · rw [Nat.min_eq_left hj]
      exact addSubAssoc hj i
    · have hr : r≤j := Nat.le_of_lt (Nat.lt_of_not_ge hj)
      rw [minRight hr,subZero hr]
      change i=i+r-r
      apply readSub
      exact Nat.add_comm r i
  · have hn : n≤i := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [subZero hn,minRight (Nat.zero_le j)]
    exact (full cert (keep i j) n).mpr (fun k hk=>Or.inl (Nat.lt_of_lt_of_le hk hn))
theorem sliceLength (cert:Cert) {α:Type u} (i j:Nat) (l:List α) :
    (l.dropSlice i j).length=l.length-min j (l.length-i) := (sliceShape cert l i j).trans (sliceCount cert i j l.length)
end Peanlib.ListSliceShape
#print axioms Peanlib.ListSliceShape.tailShift
#print axioms Peanlib.ListSliceShape.sliceShift
#print axioms Peanlib.ListSliceShape.zeroShift
#print axioms Peanlib.ListSliceShape.dropShape
#print axioms Peanlib.ListSliceShape.sliceShape
#print axioms Peanlib.ListSliceShape.sliceLt

#print axioms Peanlib.ListSliceShape.subZero
#print axioms Peanlib.ListSliceShape.undo
#print axioms Peanlib.ListSliceShape.readSub
#print axioms Peanlib.ListSliceShape.minRight
#print axioms Peanlib.ListSliceShape.addSubAssoc
#print axioms Peanlib.ListSliceShape.tailCount
#print axioms Peanlib.ListSliceShape.afterPrefix
#print axioms Peanlib.ListSliceShape.sliceCount
#print axioms Peanlib.ListSliceShape.sliceLength

#print axioms Peanlib.ListSliceShape.cancelLe

