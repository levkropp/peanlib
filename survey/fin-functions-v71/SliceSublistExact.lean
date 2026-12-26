import LastBoundaryExact
import PrefixExact
namespace Peanlib.SliceSublistExact
open Peanlib.NatRangeExact Peanlib.TakeBoundaryExact Peanlib.LastBoundaryExact Peanlib.PrefixExact Peanlib.InitsTailsExact

theorem dropSliceWithin {α:Type u} (l:List α) (n m:Nat) (h:n≤l.length) : l.dropSlice n m=l.take n++l.drop (n+m) := by
  induction n generalizing l with
  | zero=>cases l with | nil=>cases m <;> rfl | cons a l=>rw [Nat.zero_add];rfl
  | succ n ih=>
    cases l with
    | nil=>exact False.elim (Nat.not_succ_le_zero _ h)
    | cons a l=>rw [Nat.succ_add];exact congrArg (List.cons a) (ih l (Nat.le_of_succ_le_succ h))
theorem dropSlicePast {α:Type u} (l:List α) (n m:Nat) (h:l.length≤n) : l.dropSlice n m=l := by
  induction n generalizing l with
  | zero=>cases l with | nil=>rfl | cons a l=>exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih=>cases l with | nil=>rfl | cons a l=>exact congrArg (List.cons a) (ih l (Nat.le_of_succ_le_succ h))

theorem sliceEq (c:RangeCert) {α:Type u} (l:List α) (n m:Nat) : l.dropSlice n m=l.take n++l.drop (n+m) := by
  by_cases h:n≤l.length
  · exact dropSliceWithin l n m h
  · have hl:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hd:=Peanlib.ListLengthExact.lenNil (l.drop (n+m)) ((dropLen c l (n+m)).trans (Peanlib.PrefixExact.subZero (Nat.le_trans hl (Nat.le_add_right _ _))))
    rw [dropSlicePast l n m hl,(takeSelf c l n).mpr hl,hd,appNil]

theorem dropSublist {α:Type u} (l:List α) (n:Nat) : List.Sublist (l.drop n) l := by
  induction n generalizing l with
  | zero=>exact List.Sublist.refl _
  | succ n ih=>cases l with | nil=>exact List.Sublist.slnil | cons a l=>exact .cons a (ih l)

theorem sublistPrefix {α:Type u} (l:List α) {r s:List α} (h:List.Sublist r s) : List.Sublist (l++r) (l++s) := by
  induction l with | nil=>exact h | cons a l ih=>exact .cons_cons a ih

theorem sliceSublist (c:RangeCert) {α:Type u} (n m:Nat) (l:List α) : List.Sublist (l.dropSlice n m) l := by
  have h:=sublistPrefix (l.take n) (dropSublist (l.drop n) m)
  rw [dropDrop,splitAppend] at h
  exact Eq.mpr (congrArg (fun t=>List.Sublist t l) (sliceEq c l n m)) h

theorem sublistMem {α:Type u} {l r:List α} (h:List.Sublist l r) {a:α} (ha:a∈l) : a∈r := by
  induction h with
  | slnil=>exact False.elim (nomatch ha)
  | cons b h ih=>exact .tail _ (ih ha)
  | cons_cons b h ih=>cases ha with | head=>exact .head _ | tail _ ha=>exact .tail _ (ih ha)

theorem sliceSubset (c:RangeCert) {α:Type u} (n m:Nat) (l:List α) : ∀ ⦃a:α⦄,a∈l.dropSlice n m→a∈l := fun _ h=>sublistMem (sliceSublist c n m l) h

theorem sliceMem (c:RangeCert) {α:Type u} (n m:Nat) (l:List α) (a:α) (h:a∈l.dropSlice n m) : a∈l := sliceSubset c n m l h

theorem tailSubset (c:RangeCert) {α:Type u} (l:List α) : ∀ ⦃a:α⦄,a∈l.tail→a∈l := by
  intro a h
  have e:l.tail=l.dropSlice 0 1 := by cases l <;> rfl
  exact sliceMem c 0 1 l a (Eq.mp (congrArg (fun t=>a∈t) e) h)

theorem dropLastMem (c:RangeCert) {α:Type u} (l:List α) (a:α) (h:a∈l.dropLast) : a∈l := by
  have hn:l≠[]:=fun e=>by subst l;nomatch h
  exact Eq.mp (congrArg (fun t=>a∈t) (dropLastAppend c l hn)) (memAppendLeft [l.getLast hn] h)

theorem splitPA (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : l.take n++l.drop n=l := by
  have hs:=prefixDropAppend c (l.take n) l (prefixFromTake l n)
  have he:=takeLen c l n
  rw [he] at hs
  by_cases h:n≤l.length
  · have z:Nat.min n l.length=n:=Nat.min_eq_left h
    rw [z] at hs;exact hs.symm
  · have hl:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hd:=Peanlib.ListLengthExact.lenNil (l.drop n) ((dropLen c l n).trans (Peanlib.PrefixExact.subZero hl))
    rw [(takeSelf c l n).mpr hl,hd,appNil]

theorem dropTakeAppend (c:RangeCert) {α:Type u} (l:List α) (m n:Nat) : (l.drop m).take n++l.drop (m+n)=l.drop m :=
  (congrArg (List.append ((l.drop m).take n)) (dropDrop l m n).symm).trans (splitPA c (l.drop m) n)
theorem dropTakeAppendFlip (c:RangeCert) {α:Type u} (l:List α) (m n:Nat) : (l.drop m).take n++l.drop (n+m)=l.drop m := by
  rw [Nat.add_comm n m];exact dropTakeAppend c l m n
end Peanlib.SliceSublistExact
#print axioms Peanlib.SliceSublistExact.dropSliceWithin
#print axioms Peanlib.SliceSublistExact.dropSlicePast
#print axioms Peanlib.SliceSublistExact.sliceEq
#print axioms Peanlib.SliceSublistExact.dropSublist
#print axioms Peanlib.SliceSublistExact.sublistPrefix
#print axioms Peanlib.SliceSublistExact.sliceSublist
#print axioms Peanlib.SliceSublistExact.sublistMem
#print axioms Peanlib.SliceSublistExact.sliceSubset
#print axioms Peanlib.SliceSublistExact.sliceMem
#print axioms Peanlib.SliceSublistExact.tailSubset
#print axioms Peanlib.SliceSublistExact.dropLastMem
#print axioms Peanlib.SliceSublistExact.splitPA
#print axioms Peanlib.SliceSublistExact.dropTakeAppend
#print axioms Peanlib.SliceSublistExact.dropTakeAppendFlip