import LastBoundaryExact
import InitsTailsRelations
import PrefixExact
import ReplicateExact
import Mathlib.Data.List.Pairwise
namespace Peanlib.PairwiseIndexExact
open Peanlib.NatRangeExact Peanlib.InitsTailsExact Peanlib.LastBoundaryExact

theorem ordered (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) (h:l.Pairwise R) (i j:Nat) (hi:i<l.length) (hj:j<l.length) (hij:i<j) : R (l.get ⟨i,hi⟩) (l.get ⟨j,hj⟩) := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases h with
    | cons hhead htail=>
      cases j with
      | zero=>exact False.elim (Nat.not_lt_zero _ hij)
      | succ j=>
        cases i with
        | zero=>exact hhead _ (getMem l ⟨j,Nat.lt_of_succ_lt_succ hj⟩)
        | succ i=>
          have less := (cut c (i+1) j).mp hij
          have ij : i<j := less.elim (fun e=>e ▸ Nat.lt_succ_self i) (fun e=>Nat.lt_trans (Nat.lt_succ_self _) e)
          exact ih htail i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) ij

theorem orderedFin (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) (h:l.Pairwise R) (i j:Fin l.length) (hij:i<j) : R (l.get i) (l.get j) := ordered c R l h i.val j.val i.isLt j.isLt hij

theorem orderedLe (c:RangeCert) {α:Type u} (R:α→α→Prop) [Std.Refl R] (l:List α) (h:l.Pairwise R) (i j:Fin l.length) (hij:i≤j) : R (l.get i) (l.get j) := by
  cases (cut c i.val j.val).mp (Nat.lt_succ_of_le hij) with
  | inl e=>have e' : i=j:=Fin.val_inj.mp e;subst j;exact Std.Refl.refl _
  | inr e=>exact orderedFin c R l h i j e

theorem neMem {α:Type u} {l:List α} {a:α} (h:a∈l) : l≠[] := fun e=>by subst l;nomatch h

theorem headTail (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) (a:α) (h:l.Pairwise R) (ha:a∈l.tail) : R (l.head (fun e=>by subst l;nomatch ha)) a := by
  cases l with
  | nil=>exact False.elim (nomatch ha)
  | cons b l=>
    obtain ⟨i,e⟩:=memGet ha
    have z:=ordered c R (b::l) h 0 (i.val+1) (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt) (Nat.succ_pos _)
    exact e ▸ z

theorem headHead (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) (a:α) (h:l.Pairwise R) (ha:a∈l) (hh:R (l.head (neMem ha)) (l.head (neMem ha))) : R (l.head (neMem ha)) a := by
  cases l with
  | nil=>exact False.elim (nomatch ha)
  | cons b l=>cases ha with | head=>exact hh | tail _ e=>exact headTail c R (b::l) a h e

theorem headRefl (c:RangeCert) {α:Type u} (R:α→α→Prop) [Std.Refl R] (l:List α) (a:α) (h:l.Pairwise R) (ha:a∈l) : R (l.head (neMem ha)) a := headHead c R l a h ha (Std.Refl.refl _)

theorem appendRel {α:Type u} (R:α→α→Prop) (l r:List α) (h:(l++r).Pairwise R) (a b:α) (ha:a∈l) (hb:b∈r) : R a b := by
  induction l with
  | nil=>exact False.elim (nomatch ha)
  | cons x l ih=>
    cases h with
    | cons hhead htail=>
      cases ha with
      | head=>exact hhead _ (Peanlib.PrefixExact.memAppendRight l hb)
      | tail _ ha=>exact ih htail ha

theorem lastDrop (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) (a:α) (h:l.Pairwise R) (ha:a∈l.dropLast) : R a (l.getLast (fun e=>by subst l;nomatch ha)) := by
  have hn:l≠[]:=fun e=>by subst l;nomatch ha
  have he:=dropLastAppend c l hn
  exact appendRel R l.dropLast [l.getLast hn] (Eq.mpr (congrArg (List.Pairwise R) he) h) a _ ha (.head _)

theorem singleMemEq {α:Type u} {a b:α} (h:a∈[b]) : a=b := by cases h with | head=>rfl | tail _ h=>exact False.elim (nomatch h)

theorem lastLast (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) (a:α) (h:l.Pairwise R) (ha:a∈l) (hl:R (l.getLast (neMem ha)) (l.getLast (neMem ha))) : R a (l.getLast (neMem ha)) := by
  have e:=dropLastAppend c l (neMem ha)
  have hm:a∈l.dropLast++[l.getLast (neMem ha)] := Eq.mpr (congrArg (List.Mem a) e) ha
  cases Peanlib.ReplicateExact.appendMem _ _ _ hm with
  | inl h=>exact lastDrop c R l a ‹l.Pairwise R› h
  | inr hm=>exact Eq.mpr (congrArg (fun x=>R x (l.getLast (neMem ha))) (singleMemEq hm)) hl

theorem lastRefl (c:RangeCert) {α:Type u} (R:α→α→Prop) [Std.Refl R] (l:List α) (a:α) (h:l.Pairwise R) (ha:a∈l) : R a (l.getLast (neMem ha)) := lastLast c R l a h ha (Std.Refl.refl _)

theorem forallSymm (c:RangeCert) {α:Type u} (R:α→α→Prop) [Std.Symm R] (l:List α) (diag:∀ x∈l,R x x) (h:l.Pairwise R) {a b:α} (ha:a∈l) (hb:b∈l) : R a b := by
  obtain ⟨i,ei⟩:=memGet ha
  obtain ⟨j,ej⟩:=memGet hb
  by_cases hle:i.val≤j.val
  · cases (cut c i.val j.val).mp (Nat.lt_succ_of_le hle) with
    | inl e=>have eq:i=j:=Fin.val_inj.mp e;exact Eq.mp (congrArg (R a) ((ei.symm.trans (congrArg l.get eq)).trans ej)) (diag a ha)
    | inr hlt=>exact Eq.mp (congrArg₂ R ei ej) (orderedFin c R l h i j hlt)
  · exact Std.Symm.symm _ _ (Eq.mp (congrArg₂ R ej ei) (orderedFin c R l h j i (Nat.lt_of_not_ge hle)))

theorem forallDistinct (c:RangeCert) {α:Type u} (R:α→α→Prop) [Std.Symm R] (l:List α) (h:l.Pairwise R) {a b:α} (ha:a∈l) (hb:b∈l) (hne:a≠b) : R a b := by
  obtain ⟨i,ei⟩:=memGet ha
  obtain ⟨j,ej⟩:=memGet hb
  by_cases hle:i.val≤j.val
  · cases (cut c i.val j.val).mp (Nat.lt_succ_of_le hle) with
    | inl e=>have eq:i=j:=Fin.val_inj.mp e;exact False.elim (hne ((ei.symm.trans (congrArg l.get eq)).trans ej))
    | inr hlt=>exact Eq.mp (congrArg₂ R ei ej) (orderedFin c R l h i j hlt)
  · exact Std.Symm.symm _ _ (Eq.mp (congrArg₂ R ej ei) (orderedFin c R l h j i (Nat.lt_of_not_ge hle)))

theorem setPairwise (c:RangeCert) {α:Type u} (R:α→α→Prop) [Std.Symm R] (l:List α) (h:l.Pairwise R) : {x|x∈l}.Pairwise R := fun _ ha _ hb hne=>forallDistinct c R l h ha hb hne

theorem headBang (c:RangeCert) {α:Type u} [Inhabited α] (R:α→α→Prop) [Std.Refl R] (l:List α) (a:α) (h:l.Pairwise R) (ha:a∈l) : R l.head! a := by
  cases l with | nil=>exact False.elim (nomatch ha) | cons b l=>exact headRefl c R (b::l) a h ha

#print axioms forallSymm
#print axioms forallDistinct
#print axioms setPairwise
#print axioms headBang
#print axioms appendRel
#print axioms lastLast
#print axioms lastRefl
#print axioms ordered
#print axioms orderedFin
#print axioms orderedLe
#print axioms neMem
#print axioms headTail
#print axioms headHead
#print axioms headRefl
#print axioms lastDrop
end Peanlib.PairwiseIndexExact
