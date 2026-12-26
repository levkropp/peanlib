import NatRangeExact
import Mathlib.Data.List.Perm.Subperm
namespace Peanlib.NatRangeSubperm
open Peanlib.NatRangeExact

theorem snocSublist (l:List Nat) (n:Nat) : List.Sublist l (l++[n]) := by
  induction l with
  | nil=>exact .cons _ .slnil
  | cons a l ih=>exact .cons_cons a ih

theorem rangeSublist {m n:Nat} (h:m≤n) : List.Sublist (List.range m) (List.range n) := by
  induction h with
  | refl=>exact List.Sublist.refl _
  | step h ih=>exact ih.trans (by rw [rangeSucc];exact snocSublist _ _)

theorem permLen {α:Type u} {l r:List α} (h:l.Perm r) : l.length=r.length := by
  induction h with
  | nil=>rfl
  | cons a h ih=>exact congrArg Nat.succ ih
  | swap a b t=>rfl
  | trans h1 h2 ih1 ih2=>exact ih1.trans ih2
theorem sublistLen {α:Type u} {l r:List α} (h:List.Sublist l r) : l.length≤r.length := by
  induction h with
  | slnil=>exact Nat.le_refl _
  | cons a h ih=>exact Nat.le_trans ih (Nat.le_succ _)
  | cons_cons a h ih=>exact Nat.succ_le_succ ih
theorem permRefl {α:Type u} (l:List α) : l.Perm l := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>exact .cons a ih
theorem subperm (c:RangeCert) (m n:Nat) : (List.range m).Subperm (List.range n)↔m≤n := by
  constructor
  · intro h
    obtain ⟨l,hp,hs⟩:=h
    have e:=permLen hp
    have hm:=sublistLen hs
    rw [e,card c m,card c n] at hm
    exact hm
  · intro h
    exact ⟨List.range m,permRefl _,rangeSublist h⟩
end Peanlib.NatRangeSubperm
#print axioms Peanlib.NatRangeSubperm.snocSublist
#print axioms Peanlib.NatRangeSubperm.rangeSublist
#print axioms Peanlib.NatRangeSubperm.permLen
#print axioms Peanlib.NatRangeSubperm.sublistLen
#print axioms Peanlib.NatRangeSubperm.permRefl
#print axioms Peanlib.NatRangeSubperm.subperm