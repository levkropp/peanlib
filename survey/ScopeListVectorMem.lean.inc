namespace Peanlib.ScopeListSum
universe u v
theorem vecMemGetIff {α:Type u} {n:Nat} (len:VecLenUnique) (a:α) (v:Vect α n) :
    a∈v.toList ↔ ∃ i:Fin n,v.get i=a := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩:=rotMemGet h
    have h':i<n:=(vecLenValue len v) ▸ hi
    exact ⟨⟨i,h'⟩,(vecGetListPA len v ⟨i,h'⟩).trans e⟩
  · rintro ⟨i,e⟩
    have h:v.get i∈v.toList:=vecMemberGet v i
    exact e ▸ h
theorem vecNotMemEmpty {α:Type u} (outside:VecOutside) (a:α) (v:Vect α 0) : a∉v.toList := by
  rw [vecEmptyValue outside v]
  intro h
  cases h
theorem vecMemConsIff {α:Type u} {n:Nat} (len:VecLenUnique) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (v:Vect α n) :
    b∈(List.Vector.cons a v).toList ↔ b=a ∨ b∈v.toList := by
  constructor
  · intro h
    obtain ⟨⟨i,hi⟩,e⟩:=(vecMemGetIff len b _).mp h
    cases i with
    | zero=>exact Or.inl (e.symm.trans (vecConsHeadValue zero a v))
    | succ i=>
      let j:Fin n:=⟨i,(nLtIff _ _).mp (unshift n i ((nLtIff _ _).mpr hi))⟩
      have e':(List.Vector.cons a v).get j.succ=b:=e
      exact Or.inr ((vecMemGetIff len b v).mpr ⟨j,(vecConsSuccValue shift a v j).symm.trans e'⟩)
  · intro h
    cases h with
    | inl e=>exact (vecMemGetIff len b _).mpr ⟨vecZeroIdx n,(vecConsHeadValue zero a v).trans e.symm⟩
    | inr h=>obtain ⟨i,e⟩:=(vecMemGetIff len b v).mp h
             exact (vecMemGetIff len b _).mpr ⟨i.succ,(vecConsSuccValue shift a v i).trans e⟩
theorem vecMemSuccIff {α:Type u} {n:Nat} (len:VecLenUnique) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (v:Vect α (n+1)) :
    a∈v.toList ↔ a=v.head ∨ a∈v.tail.toList := by
  have eqv:List.Vector.cons v.head v.tail=v:=vecDecomp zero v
  exact Iff.intro (fun h=>(vecMemConsIff len shift unshift zero _ _ _).mp (eqv.symm ▸ h))
    (fun h=>eqv ▸ (vecMemConsIff len shift unshift zero _ _ _).mpr h)
theorem vecMemPred {α:Type u} {n:Nat} (outside:VecOutside) (a:α) (v:Vect α n) (h:a∈v.tail.toList) : a∈v.toList := by
  cases n with
  | zero=>exact False.elim (vecNotMemEmpty outside a v.tail h)
  | succ n=>exact vecTailMem v h
theorem vecMapMemIff {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (b:β) (v:Vect α n) (f:α→β) :
    b∈(vecMap f v).toList ↔ ∃ a:α,a∈v.toList ∧ f a=b := by
  constructor
  · intro h
    obtain ⟨i,e⟩:=(vecMemGetIff len b _).mp h
    exact ⟨v.get i,vecMemberGet v i,(vecMapGet len f v i).symm.trans e⟩
  · rintro ⟨a,ha,e⟩
    obtain ⟨i,hi⟩:=(vecMemGetIff len a v).mp ha
    exact (vecMemGetIff len b _).mpr ⟨i,(vecMapGet len f v i).trans ((congrArg f hi).trans e)⟩
theorem vecMapMemSuccIff {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (b:β) (v:Vect α (n+1)) (f:α→β) :
    b∈(vecMap f v).toList ↔ f v.head=b ∨ ∃ a:α,a∈v.tail.toList ∧ f a=b := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩:=(vecMapMemIff len b v f).mp h
    cases (vecMemSuccIff len shift unshift zero a v).mp ha with
    | inl h=>exact Or.inl ((congrArg f h).symm.trans e)
    | inr h=>exact Or.inr ⟨a,h,e⟩
  · intro h
    cases h with
    | inl h=>exact (vecMapMemIff len b v f).mpr ⟨v.head,vecHeadMem v,h⟩
    | inr h=>obtain ⟨a,ha,e⟩:=h
             exact (vecMapMemIff len b v f).mpr ⟨a,vecTailMem v ha,e⟩
end Peanlib.ScopeListSum
