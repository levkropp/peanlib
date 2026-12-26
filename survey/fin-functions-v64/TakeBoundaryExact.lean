import ReplicateExact
import Mathlib.Data.List.TakeDrop
namespace Peanlib.TakeBoundaryExact
open Peanlib.NatRangeExact Peanlib.ReplicateExact Peanlib.FinCountClean Peanlib.ListUnitShape

theorem minRight {m n:Nat} (h:n≤m) : Nat.min m n=n := by
  by_cases g:m≤n
  · exact (Nat.min_eq_left g).trans (Nat.le_antisymm g h)
  · exact if_neg g

theorem minLeftBound (m n:Nat) : Nat.min m n≤m := by
  by_cases h:m≤n
  · exact Eq.mpr (congrArg (fun k=>k≤m) (show Nat.min m n=m from Nat.min_eq_left h)) (Nat.le_refl _)
  · exact Eq.mpr (congrArg (fun k=>k≤m) (show Nat.min m n=n from if_neg h)) (Nat.le_of_lt (Nat.lt_of_not_ge h))

theorem minSucc (m n:Nat) : Nat.min (m+1) (n+1)=Nat.min m n+1 := by
  by_cases h:m≤n
  · exact (show Nat.min (m+1) (n+1)=m+1 from Nat.min_eq_left (Nat.succ_le_succ h)).trans (congrArg Nat.succ (show Nat.min m n=m from Nat.min_eq_left h)).symm
  · have hn:n≤m:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    exact (minRight (Nat.succ_le_succ hn)).trans (congrArg Nat.succ (minRight hn)).symm

theorem takeShape {α:Type u} (l:List α) (n:Nat) : (l.take n).length=tally unit (Nat.min n l.length) := by
  induction n generalizing l with
  | zero=>exact congrArg (tally unit) (show Nat.min 0 l.length=0 from Nat.min_eq_left (Nat.zero_le _)).symm
  | succ n ih=>
    cases l with
    | nil=>exact congrArg (tally unit) (minRight (Nat.zero_le (n+1))).symm
    | cons a l=>
      change (l.take n).length+1=tally unit (Nat.min (n+1) (l.length+1))
      rw [minSucc,ih]
      rfl

theorem takeLen (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : (l.take n).length=Nat.min n l.length := (takeShape l n).trans (unitIdentity (sumCert c) _)

theorem fullTake {α:Type u} (l:List α) (n:Nat) (h:(l.take n).length=l.length) : l.take n=l := by
  induction n generalizing l with
  | zero=>cases l with | nil=>rfl | cons a l=>exact False.elim (Nat.noConfusion h)
  | succ n ih=>cases l with | nil=>rfl | cons a l=>exact congrArg (List.cons a) (ih l (Nat.succ.inj h))

theorem takeSelf (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : l.take n=l↔l.length≤n := by
  constructor
  · intro h;have e:=(takeLen c l n).symm.trans (congrArg List.length h)
    exact Eq.mp (congrArg (fun k=>k≤n) e) (minLeftBound n l.length)
  · intro h;exact fullTake l n ((takeLen c l n).trans (minRight h))
theorem selfTake (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : l=l.take n↔l.length≤n := ⟨fun h=>(takeSelf c l n).mp h.symm,fun h=>((takeSelf c l n).mpr h).symm⟩

theorem appNil {α:Type u} (l:List α) : l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem takeAppPrefix {α:Type u} (l r:List α) (n:Nat) (h:n≤l.length) : (l++r).take n=l.take n := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>cases l with | nil=>exact False.elim (Nat.not_succ_le_zero _ h) | cons a l=>exact congrArg (List.cons a) (ih l (Nat.le_of_succ_le_succ h))

theorem takeLeft (c:RangeCert) {α:Type u} (l r:List α) (n:Nat) : (l++r).take n=l.take n↔r=[]∨n≤l.length := by
  constructor
  · intro h
    by_cases e:r=[]
    · exact Or.inl e
    · apply Or.inr
      by_cases hn:n≤l.length
      · exact hn
      · have hl:l.length<n:=Nat.lt_of_not_ge hn
        have hr:0<r.length := by cases r with | nil=>exact False.elim (e rfl) | cons a r=>exact Nat.succ_pos _
        have ht:l.length<(l++r).length := Eq.mpr (congrArg (fun k=>l.length<k) (appendLen l r)) (Nat.lt_add_of_pos_right hr)
        have eqLen:Nat.min n (l++r).length=Nat.min n l.length := (takeLen c (l++r) n).symm.trans ((congrArg List.length h).trans (takeLen c l n))
        rw [minRight (Nat.le_of_lt hl)] at eqLen
        have hm:l.length<Nat.min n (l++r).length := by
          by_cases u:n≤(l++r).length
          · exact Eq.mpr (congrArg (fun t=>l.length<t) (show Nat.min n (l++r).length=n from Nat.min_eq_left u)) hl
          · exact Eq.mpr (congrArg (fun t=>l.length<t) (minRight (Nat.le_of_lt (Nat.lt_of_not_ge u)))) ht
        rw [eqLen] at hm;exact False.elim (Nat.lt_irrefl _ hm)
  · intro h;cases h with | inl e=>subst r;rw [appNil] | inr h=>exact takeAppPrefix l r n h

theorem leftTake (c:RangeCert) {α:Type u} (l r:List α) (n:Nat) : l.take n=(l++r).take n↔r=[]∨n≤l.length :=
  ⟨fun h=>(takeLeft c l r n).mp h.symm,fun h=>((takeLeft c l r n).mpr h).symm⟩
theorem dropShape {α:Type u} (l:List α) (n:Nat) : (l.drop n).length=tally unit (l.length-n) := by
  induction n generalizing l with
  | zero=>
    induction l with
    | nil=>rfl
    | cons a l ih=>exact congrArg Nat.succ ih
  | succ n ih=>
    cases l with
    | nil=>exact congrArg (tally unit) (Nat.zero_sub (n+1)).symm
    | cons a l=>exact (ih l).trans (congrArg (tally unit) (Nat.succ_sub_succ l.length n)).symm

theorem dropLen (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : (l.drop n).length=l.length-n :=
  (dropShape l n).trans (unitIdentity (sumCert c) _)

theorem subPos {m n:Nat} (h:n<m) : 0<m-n := by
  induction n generalizing m with
  | zero=>exact h
  | succ n ih=>cases m with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ m=>exact Eq.mpr (congrArg (Nat.lt 0) (Nat.succ_sub_succ m n)) (ih (Nat.lt_of_succ_lt_succ h))

theorem dropGetNative {α:Type u} (l:List α) (n:Nat) (h:n<l.length) (hp:0<(l.drop n).length) : l.get ⟨n,h⟩::l.drop (n+1)=l.drop n := by
  induction n generalizing l with
  | zero=>cases l with | nil=>exact False.elim (Nat.not_lt_zero _ hp) | cons a l=>rfl
  | succ n ih=>cases l with | nil=>exact False.elim (Nat.not_lt_zero _ hp) | cons a l=>exact ih l (Nat.lt_of_succ_lt_succ h) hp

theorem dropGet (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (h:n<l.length) : l.get ⟨n,h⟩::l.drop (n+1)=l.drop n :=
  dropGetNative l n h (Eq.mpr (congrArg (Nat.lt 0) (dropLen c l n)) (subPos h))
theorem dropGetFin (c:RangeCert) {α:Type u} (l:List α) (n:Fin l.length) : l.get n::l.drop (n.val+1)=l.drop n.val := dropGet c l n.val n.isLt

theorem takeOneDrop (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (h:n<l.length) : (l.drop n).take 1=[l.get ⟨n,h⟩] := by
  rw [←dropGet c l n h];rfl

theorem takeConcatNative {α:Type u} (l:List α) (n:Nat) (h:n<l.length) (hl:(l.take n).length=n) : l.take n++[l.get ⟨n,h⟩]=l.take (n+1) := by
  induction n generalizing l with
  | zero=>cases l with | nil=>exact False.elim (Nat.not_lt_zero _ h) | cons a l=>rfl
  | succ n ih=>
    cases l with
    | nil=>exact False.elim (Nat.noConfusion hl)
    | cons a l=>exact congrArg (List.cons a) (ih l (Nat.lt_of_succ_lt_succ h) (Nat.succ.inj hl))

theorem takeConcat (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (h:n<l.length) : l.take n++[l.get ⟨n,h⟩]=l.take (n+1) :=
  takeConcatNative l n h ((takeLen c l n).trans (Nat.min_eq_left (Nat.le_of_lt h)))
end Peanlib.TakeBoundaryExact
#print axioms Peanlib.TakeBoundaryExact.minRight
#print axioms Peanlib.TakeBoundaryExact.minLeftBound
#print axioms Peanlib.TakeBoundaryExact.minSucc
#print axioms Peanlib.TakeBoundaryExact.takeShape
#print axioms Peanlib.TakeBoundaryExact.takeLen
#print axioms Peanlib.TakeBoundaryExact.fullTake
#print axioms Peanlib.TakeBoundaryExact.takeSelf
#print axioms Peanlib.TakeBoundaryExact.selfTake
#print axioms Peanlib.TakeBoundaryExact.appNil
#print axioms Peanlib.TakeBoundaryExact.takeAppPrefix
#print axioms Peanlib.TakeBoundaryExact.takeLeft
#print axioms Peanlib.TakeBoundaryExact.leftTake
#print axioms Peanlib.TakeBoundaryExact.dropShape
#print axioms Peanlib.TakeBoundaryExact.dropLen
#print axioms Peanlib.TakeBoundaryExact.subPos
#print axioms Peanlib.TakeBoundaryExact.dropGetNative
#print axioms Peanlib.TakeBoundaryExact.dropGet
#print axioms Peanlib.TakeBoundaryExact.dropGetFin
#print axioms Peanlib.TakeBoundaryExact.takeOneDrop
#print axioms Peanlib.TakeBoundaryExact.takeConcatNative
#print axioms Peanlib.TakeBoundaryExact.takeConcat