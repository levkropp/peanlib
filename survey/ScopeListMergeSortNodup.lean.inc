
namespace Peanlib.ScopeListSum
universe u
theorem msNodupTransportPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l r:List α} (p:l.Perm r) (h:l.Nodup) : r.Nodup := by
  induction p with
  | nil=>exact h
  | cons a p ih=>
    apply List.Pairwise.cons
    · intro x hx
      exact sortHeadRelPA shift unshift zero (fun x y:α=>x≠y) a x _ h (rotPermMem p.symm hx)
    · exact ih (sortPairTail h)
  | swap a b l=>
    have htail:=sortPairTail h
    apply List.Pairwise.cons
    · intro x hx
      cases (sortConsMemIff x b l).mp hx with
      | inl e=>exact e.symm ▸ (fun eab=>sortHeadRelPA shift unshift zero (fun x y:α=>x≠y) b a _ h (List.Mem.head _) eab.symm)
      | inr hm=>exact sortHeadRelPA shift unshift zero (fun x y:α=>x≠y) a x _ htail hm
    · apply List.Pairwise.cons
      · intro x hx
        exact sortHeadRelPA shift unshift zero (fun x y:α=>x≠y) b x _ h (List.Mem.tail _ hx)
      · exact sortPairTail htail
  | trans p q ih iq=>exact iq (ih h)
theorem msNodupIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (le:α→α→Bool) :
    (mergeSortCFFun l le).Nodup↔l.Nodup :=
  ⟨msNodupTransportPA shift unshift zero (msPerm l le),msNodupTransportPA shift unshift zero (msPerm l le).symm⟩
end Peanlib.ScopeListSum
