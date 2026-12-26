
namespace Peanlib.ScopeListSum
universe u
set_option linter.style.haveILetI false
def insertDecMemCF {α:Type u} [DecidableEq α] (a:α) (l:List α) : Decidable (a∈l) :=
  decidable_of_decidable_of_iff (basicElemIffCF a l)
theorem insertItePA {α:Type u} [DecidableEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) :
    l.insert a=@ite (List α) (a∈l) (insertDecMemCF a l) l (a::l) := by
  change (if List.elem a l then l else a::l)=_
  letI : Decidable (a∈l) := insertDecMemCF a l
  by_cases h:a∈l
  · obtain ⟨i,e⟩:=basicMemGetPA shift zero h
    have hx:a∈l:=e ▸ basicGetMemPA unshift l i
    have he:List.elem a l=true:=(basicElemIffCF a l).mpr hx
    rw [he,if_pos h]; rfl
  · have he:List.elem a l=false:=by
      cases e:List.elem a l with
      | false=>rfl
      | true=>
        have hm: a∈l:=(basicElemIffCF a l).mp e
        obtain ⟨i,ei⟩:=basicMemGetPA shift zero hm
        exact False.elim (h (ei ▸ basicGetMemPA unshift l i))
    rw [he,if_neg h]; rfl
theorem insertSuffixPA {α:Type u} [DecidableEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) : l.IsSuffix (l.insert a) := by
  rw [insertItePA shift unshift zero]
  letI : Decidable (a∈l) := insertDecMemCF a l
  by_cases h:a∈l
  · rw [if_pos h]
  · rw [if_neg h]; exact ⟨[a],rfl⟩
theorem insertInfixPA {α:Type u} [DecidableEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) : l.IsInfix (l.insert a) := by
  obtain ⟨p,eq⟩:=insertSuffixPA shift unshift zero a l
  exact ⟨p,[],(basicAppendNilRightPA shift zero _).trans eq⟩
theorem insertSublistPA {α:Type u} [DecidableEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) : l.Sublist (l.insert a) := by
  rw [insertItePA shift unshift zero]
  letI : Decidable (a∈l) := insertDecMemCF a l
  by_cases h:a∈l
  · rw [if_pos h]
  · rw [if_neg h]; exact List.Sublist.cons _ (List.Sublist.refl _)
theorem insertSubsetPA {α:Type u} [DecidableEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) : l⊆l.insert a := by
  rw [insertItePA shift unshift zero]
  letI : Decidable (a∈l) := insertDecMemCF a l
  by_cases h:a∈l
  · rw [if_pos h]; exact fun ⦃_⦄ hm=>hm
  · rw [if_neg h]; exact fun ⦃_⦄ hm=>List.Mem.tail _ hm
end Peanlib.ScopeListSum
