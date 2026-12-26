namespace Peanlib.ScopeListSum
theorem sortSizeTail {α:Type u} (a:α) (l:List α) : sizeOf l<sizeOf (a::l) := by
  change sizeOf l<1+sizeOf a+sizeOf l
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.add_comm (1+sizeOf a) (sizeOf l)).symm ▸ Nat.add_le_add_left (Nat.le_add_right 1 (sizeOf a)) (sizeOf l))
def sortMergeCF {α:Type u} (xs ys:List α) (le:α→α→Bool) : List α :=
  match xs,ys with
  | [],ys=>ys
  | xs,[]=>xs
  | x::xs,y::ys=>
    if le x y then x::sortMergeCF xs (y::ys) le
    else y::sortMergeCF (x::xs) ys le
termination_by (xs,ys)
decreasing_by
  · exact Prod.Lex.left _ _ (sortSizeTail x xs)
  · exact Prod.Lex.right _ (sortSizeTail y ys)
theorem sortMergeNilL {α:Type u} (ys:List α) (le:α→α→Bool) : sortMergeCF [] ys le=ys := by
  delta sortMergeCF sortMergeCF._unary
  rw [WellFounded.fix_eq]
theorem sortMergeNilR {α:Type u} (xs:List α) (le:α→α→Bool) : sortMergeCF xs [] le=xs := by
  cases xs with
  | nil=>exact sortMergeNilL [] le
  | cons a l=>
    delta sortMergeCF sortMergeCF._unary
    rw [WellFounded.fix_eq]
theorem sortMergeCons {α:Type u} (a b:α) (l t:List α) (le:α→α→Bool) :
    sortMergeCF (a::l) (b::t) le=if le a b then a::sortMergeCF l (b::t) le else b::sortMergeCF (a::l) t le := by
  delta sortMergeCF sortMergeCF._unary
  conv => lhs; rw [WellFounded.fix_eq]
  rfl
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
theorem sortAppendConsPerm {α:Type u} (a:α) (l t:List α) : List.Perm (a::(l++t)) (l++a::t) := by
  induction l with
  | nil=>exact List.Perm.refl _
  | cons b l ih=>exact (List.Perm.swap b a _).trans (List.Perm.cons b ih)
theorem sortMergePermCF {α:Type u} (l t:List α) (le:α→α→Bool) : List.Perm (sortMergeCF l t le) (l++t) := by
  cases l with
  | nil=>rw [sortMergeNilL];exact List.Perm.refl _
  | cons a l=>cases t with
    | nil=>rw [sortMergeNilR,rotAppendNil]
    | cons b t=>
      rw [sortMergeCons]
      by_cases h:le a b
      · rw [if_pos h]
        exact List.Perm.cons a (sortMergePermCF l (b::t) le)
      · rw [if_neg h]
        exact (List.Perm.cons b (sortMergePermCF (a::l) t le)).trans (sortAppendConsPerm b (a::l) t)
termination_by l.length+t.length
decreasing_by
  · exact Nat.add_lt_add_right (Nat.lt_succ_self _) _
  · exact Nat.add_lt_add_left (Nat.lt_succ_self _) _
theorem sortAppendMemCF {α:Type u} (a:α) (l t:List α) : a∈l++t↔a∈l∨a∈t := by
  induction l with
  | nil=>exact ⟨Or.inr,fun h=>h.elim (fun hn=>False.elim (nomatch hn)) id⟩
  | cons b l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact Or.inl (List.Mem.head _)
      | tail _ h=>
        cases ih.mp h with
        | inl h=>exact Or.inl (List.Mem.tail b h)
        | inr h=>exact Or.inr h
    · intro h
      cases h with
      | inl h=>cases h with
        | head=>exact List.Mem.head _
        | tail _ h=>exact List.Mem.tail b (ih.mpr (Or.inl h))
      | inr h=>exact List.Mem.tail b (ih.mpr (Or.inr h))
theorem sortMergeMemCF {α:Type u} (a:α) (l t:List α) (le:α→α→Bool) :
    a∈sortMergeCF l t le↔a∈l∨a∈t :=
  let h:=sortMergePermCF l t le
  (Iff.intro (rotPermMem h) (rotPermMem h.symm)).trans (sortAppendMemCF a l t)
theorem sortMergePairwisePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (l t:List α) (hp:List.Pairwise r l) (hq:List.Pairwise r t) : List.Pairwise r (sortMergeCF l t (fun a b=>decide (r a b))) := by
  cases l with
  | nil=>rw [sortMergeNilL];exact hq
  | cons a l=>cases t with
    | nil=>rw [sortMergeNilR];exact hp
    | cons b t=>
      rw [sortMergeCons]
      by_cases h:r a b
      · rw [if_pos (sortDecideTrue _ h)]
        apply List.Pairwise.cons
        · intro x hx
          cases (sortMergeMemCF x l (b::t) _).mp hx with
          | inl h=>exact sortHeadRelPA shift unshift zero r a x l hp h
          | inr hx=>
            cases (sortConsMemIff x b t).mp hx with
            | inl e=>exact e.symm ▸ h
            | inr hx=>exact trans_of r h (sortHeadRelPA shift unshift zero r b x t hq hx)
        · exact sortMergePairwisePA shift unshift zero r l (b::t) (sortPairTail hp) hq
      · rw [if_neg (fun e=>Bool.noConfusion ((sortDecideFalse _ h).symm.trans e))]
        have hr:r b a:=(total_of r a b).resolve_left h
        apply List.Pairwise.cons
        · intro x hx
          cases (sortMergeMemCF x (a::l) t _).mp hx with
          | inr h=>exact sortHeadRelPA shift unshift zero r b x t hq h
          | inl hx=>
            cases (sortConsMemIff x a l).mp hx with
            | inl e=>exact e.symm ▸ hr
            | inr hx=>exact trans_of r hr (sortHeadRelPA shift unshift zero r a x l hp hx)
        · exact sortMergePairwisePA shift unshift zero r (a::l) t hp (sortPairTail hq)
termination_by l.length+t.length
decreasing_by
  · subst_vars; exact Nat.add_lt_add_right (Nat.lt_succ_self _) _
  · subst_vars; exact Nat.add_lt_add_left (Nat.lt_succ_self _) _
end Peanlib.ScopeListSum
