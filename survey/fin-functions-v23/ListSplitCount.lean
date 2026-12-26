import ListSliceShape
import Mathlib.Data.List.SplitLengths
namespace Peanlib.ListSplitCount
open Peanlib.NatCountExtra
open Peanlib.ListSliceShape (minRight tailCount dropShape)
theorem reverseAuxLength {α:Type u} (l r:List α) : (l.reverseAux r).length=l.length+r.length := by
  induction l generalizing r with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (ih (a::r)).trans (Nat.succ_add _ _).symm
theorem reverseLength {α:Type u} (l:List α) : l.reverse.length=l.length := reverseAuxLength l []
theorem prefixCount (cert:Cert) (n m:Nat) : Nat.count (fun j=>j<n) m=min n m := by
  by_cases h:n≤m
  · obtain ⟨r,e⟩ := Nat.le.dest h
    subst m
    rw [addCount cert,Nat.min_eq_left (Nat.le_add_right n r)]
    have first := (full cert (fun j=>j<n) n).mpr (fun j hj=>hj)
    have last := (empty cert (fun j=>n+j<n) r).mpr (fun j _ h=>Nat.not_lt_of_ge (Nat.le_add_right n j) h)
    rw [first,last]
  · have hm : m≤n := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [minRight hm]
    exact (full cert (fun j=>j<n) m).mpr (fun j hj=>Nat.lt_of_lt_of_le hj hm)
theorem goCard (cert:Cert) {α:Type u} (orig xs acc:List α) (n:Nat) (h:orig.length=acc.length+xs.length) :
    (List.splitAt.go orig xs n acc).1.length=acc.length+Nat.count (fun j=>j<n) xs.length := by
  induction xs generalizing n acc with
  | nil => cases n <;> exact h
  | cons a xs ih =>
    cases n with
    | zero =>
      change acc.reverse.length=acc.length+Nat.count (fun j=>j<0) (xs.length+1)
      rw [reverseLength,(empty cert (fun j=>j<0) (xs.length+1)).mpr (fun j _=>Nat.not_lt_zero j)]
    | succ n =>
      change (List.splitAt.go orig xs n (a::acc)).1.length=acc.length+Nat.count (fun j=>j<n+1) (xs.length+1)
      have h' : orig.length=(a::acc).length+xs.length := h.trans (Nat.succ_add _ _).symm
      rw [ih (a::acc) n h',succHead cert]
      have sh := congrCount (fun j=>j+1<n+1) (fun j=>j<n) xs.length (fun j _=>⟨Nat.lt_of_succ_lt_succ,Nat.succ_lt_succ⟩)
      rw [sh,if_pos (Nat.succ_pos n)]
      exact (Nat.add_right_comm acc.length 1 _).trans (Nat.add_assoc _ _ _)
theorem goDrop {α:Type u} (orig xs acc:List α) (n:Nat) : (List.splitAt.go orig xs n acc).2=xs.drop n := by
  induction xs generalizing n acc with
  | nil => cases n <;> rfl
  | cons a xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih (a::acc) n
theorem firstLength (cert:Cert) {α:Type u} (l:List α) (n:Nat) : (l.splitAt n).1.length=min n l.length :=
  (goCard cert l l [] n (Nat.zero_add _).symm).trans ((Nat.zero_add _).trans (prefixCount cert n l.length))
theorem secondLength (cert:Cert) {α:Type u} (l:List α) (n:Nat) : (l.splitAt n).2.length=l.length-n :=
  (congrArg List.length (goDrop l l [] n)).trans ((dropShape cert l n).trans (tailCount cert n l.length))
theorem firstBound (cert:Cert) {α:Type u} (l:List α) (n:Nat) : (l.splitAt n).1.length≤n := by
  rw [firstLength cert]
  by_cases h:n≤l.length
  · rw [Nat.min_eq_left h]
  · rw [minRight (Nat.le_of_lt (Nat.lt_of_not_ge h))]
    exact Nat.le_of_lt (Nat.lt_of_not_ge h)
theorem firstExact (cert:Cert) {α:Type u} (l:List α) (n:Nat) (h:n≤l.length) : (l.splitAt n).1.length=n :=
  (firstLength cert l n).trans (Nat.min_eq_left h)
theorem chunksLen {α:Type u} (l:List α) (sz:List Nat) : (sz.splitLengths l).length=sz.length := by
  induction sz generalizing l with
  | nil => rfl
  | cons n sz ih => exact congrArg Nat.succ (ih (l.splitAt n).2)
theorem chunkIndex {α:Type u} (l:List α) (sz:List Nat) (i:Nat) (hi:i<(sz.splitLengths l).length) : i<sz.length :=
  (chunksLen l sz) ▸ hi
theorem getBound (cert:Cert) {α:Type u} (l:List α) (sz:List Nat) (i:Nat) (hi:i<(sz.splitLengths l).length) :
    ((sz.splitLengths l)[i]).length≤sz[i]'(chunkIndex l sz i hi) := by
  induction sz generalizing l i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons n sz ih =>
    cases i with
    | zero => exact firstBound cert l n
    | succ i => exact ih (l.splitAt n).2 i (Nat.lt_of_succ_lt_succ hi)
theorem memberBound (cert:Cert) {α:Type u} (l:List α) (sz:List Nat) (b:Nat) (h:∀ n∈sz,n≤b) :
    ∀ l₂∈sz.splitLengths l,l₂.length≤b := by
  induction sz generalizing l with
  | nil => exact fun _ h=>nomatch h
  | cons n sz ih =>
    intro l₂ h₂
    change l₂∈(l.splitAt n).1::sz.splitLengths (l.splitAt n).2 at h₂
    cases h₂ with
    | head => exact Nat.le_trans (firstBound cert l n) (h n (.head _))
    | tail _ h₂ => exact ih (l.splitAt n).2 (fun j hj=>h j (.tail _ hj)) l₂ h₂
end Peanlib.ListSplitCount
#print axioms Peanlib.ListSplitCount.reverseAuxLength
#print axioms Peanlib.ListSplitCount.reverseLength
#print axioms Peanlib.ListSplitCount.prefixCount
#print axioms Peanlib.ListSplitCount.goCard
#print axioms Peanlib.ListSplitCount.goDrop
#print axioms Peanlib.ListSplitCount.firstLength
#print axioms Peanlib.ListSplitCount.secondLength
#print axioms Peanlib.ListSplitCount.firstBound
#print axioms Peanlib.ListSplitCount.firstExact
#print axioms Peanlib.ListSplitCount.chunksLen
#print axioms Peanlib.ListSplitCount.chunkIndex
#print axioms Peanlib.ListSplitCount.getBound
#print axioms Peanlib.ListSplitCount.memberBound
