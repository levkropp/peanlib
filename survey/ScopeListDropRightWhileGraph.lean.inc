
namespace Peanlib.ScopeListSum
universe u
theorem dwEmptyPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (h:l.length=0) : l=[] := by
  apply basicExtGetPA shift zero _ _ h
  intro i hi hj
  exact False.elim (Nat.not_lt_zero _ hj)
theorem dwRdropNilPA {α:Type u} (shift:VecShift) (zero:VecZero) (n:Nat) : List.rdrop ([]:List α) n=[] := by
  apply dwEmptyPA shift zero
  unfold List.rdrop
  change (List.take (0-n) []).length=0
  rw [Nat.zero_sub]
  rfl
theorem dwRtakeNilPA {α:Type u} (shift:VecShift) (zero:VecZero) (n:Nat) : List.rtake ([]:List α) n=[] := by
  apply dwEmptyPA shift zero
  unfold List.rtake
  change (List.drop (0-n) []).length=0
  rw [Nat.zero_sub]
  rfl
theorem dwRdropWhileNilPA {α:Type u} (shift:VecShift) (zero:VecZero) (p:α→Bool) : List.rdropWhile p []=[] :=
  dwEmptyPA shift zero _ rfl
theorem dwRtakeWhileNilPA {α:Type u} (shift:VecShift) (zero:VecZero) (p:α→Bool) : List.rtakeWhile p []=[] :=
  dwEmptyPA shift zero _ rfl
theorem dwDropConcatPA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (p:α→Bool) (l:List α) (a:α) :
    List.rdropWhile p (l++[a])=if p a then List.rdropWhile p l else l++[a] := by
  unfold List.rdropWhile
  rw [basicReverseConcatPA shift zero strict comp]
  change (bif p a then l.reverse.dropWhile p else a::l.reverse).reverse=if p a then (l.reverse.dropWhile p).reverse else l++[a]
  cases h:p a
  · exact (basicReverseConsPA shift zero strict _ _).trans (congrArg (fun t=>t++[a]) (basicReverseInvPA shift zero comp l))
  · rfl
theorem dwTakeConcatPA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (p:α→Bool) (l:List α) (a:α) :
    List.rtakeWhile p (l++[a])=if p a then List.rtakeWhile p l++[a] else [] := by
  unfold List.rtakeWhile
  rw [basicReverseConcatPA shift zero strict comp]
  change (bif p a then a::l.reverse.takeWhile p else []).reverse=if p a then (l.reverse.takeWhile p).reverse++[a] else []
  cases h:p a
  · rfl
  · exact basicReverseConsPA shift zero strict _ _
theorem dwLeftSplitCF {α:Type u} (p:α→Bool) (l:List α) : l.takeWhile p++l.dropWhile p=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (bif p a then a::l.takeWhile p else [])++(bif p a then l.dropWhile p else a::l)=a::l
    cases h:p a
    · rfl
    · exact congrArg (List.cons a) ih
theorem dwRightSplitPA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (p:α→Bool) (l:List α) :
    l.rdropWhile p++l.rtakeWhile p=l := by
  have e:=congrArg List.reverse (dwLeftSplitCF p l.reverse)
  rw [palReverseAppendCF,basicReverseInvPA shift zero comp] at e
  exact e
theorem dwDropPrefixPA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (p:α→Bool) (l:List α) :
    l.rdropWhile p <+: l := ⟨l.rtakeWhile p,dwRightSplitPA shift zero comp p l⟩
theorem dwTakeSuffixPA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (p:α→Bool) (l:List α) :
    l.rtakeWhile p <:+ l := ⟨l.rdropWhile p,dwRightSplitPA shift zero comp p l⟩
theorem dwDropReversePA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (p:α→Bool) (l:List α) :
    l.reverse.rdropWhile p=(l.dropWhile p).reverse := by
  unfold List.rdropWhile
  rw [basicReverseInvPA shift zero comp]
theorem dwTakeReversePA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (p:α→Bool) (l:List α) :
    l.reverse.rtakeWhile p=(l.takeWhile p).reverse := by
  unfold List.rtakeWhile
  rw [basicReverseInvPA shift zero comp]
theorem dwLastSnocCF {α:Type u} (l:List α) (a:α) (h:l++[a]≠[]) : (l++[a]).getLast h=a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have hn:l++[a]≠[]:=by cases l <;> intro h <;> cases h
    cases l with
    | nil=>rfl
    | cons c l=>exact ih hn
theorem dwSnocNeCF {α:Type u} (l:List α) (a:α) : l++[a]≠[] := by cases l <;> intro h <;> cases h
theorem dwTakeNilIffPA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (p:α→Bool) (l:List α) :
    l.rtakeWhile p=[]↔∀ hl:l≠[],¬p (l.getLast hl) := by
  cases palSnocCF l with
  | inl e=>subst l;exact ⟨fun _ h=>False.elim (h rfl),fun _=>dwRtakeWhileNilPA shift zero p⟩
  | inr h=>
    obtain ⟨t,a,rfl⟩:=h
    rw [dwTakeConcatPA shift zero strict comp]
    constructor
    · intro e hn
      rw [dwLastSnocCF t a hn]
      intro ha
      rw [if_pos ha] at e
      exact dwSnocNeCF _ _ e
    · intro h
      have ha:=h (dwSnocNeCF t a)
      rw [dwLastSnocCF t a] at ha
      rw [if_neg ha]
theorem dwTakeMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Bool) (l:List α) (x:α) (h:x∈l.takeWhile p) : p x := by
  induction l with
  | nil=>nomatch h
  | cons a l ih=>
    change x∈(bif p a then a::l.takeWhile p else []) at h
    cases e:p a
    · rw [e] at h
      nomatch h
    · rw [e] at h
      cases (basicConsMemPA shift unshift zero x a _).mp h with
      | inl he=>exact he ▸ e
      | inr hx=>exact ih hx

theorem dwRtakeMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (p:α→Bool) (l:List α) (x:α) (h:x∈l.rtakeWhile p) : p x :=
  dwTakeMemPA shift unshift zero p _ x (basicReverseMemPA shift unshift zero comp _ _ h)
theorem dwTakeLeftNilIffPA {α:Type u} (zero:VecZero) (p:α→Bool) (l:List α) :
    l.takeWhile p=[]↔∀ hl:0<l.length,¬p (l.get ⟨0,hl⟩) := by
  cases l with
  | nil=>exact ⟨fun _ h=>False.elim (Nat.not_lt_zero _ h),fun _=>rfl⟩
  | cons a l=>
    have hp:0<(a::l).length:=(nLtIff _ _).mp (zero _)
    change (bif p a then a::l.takeWhile p else [])=[]↔_
    constructor
    · intro e h ha
      change p a=true at ha
      rw [ha] at e
      cases e
    · intro he
      have hn:¬p a:=he hp
      cases e:p a
      · rfl
      · exact False.elim (hn e)
theorem dwTakeLenBoundCF {α:Type u} (p:α→Bool) (l:List α) : (l.takeWhile p).length≤l.length := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons a l ih=>
    change (bif p a then a::l.takeWhile p else []).length≤l.length+1
    cases e:p a
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ih
theorem dwTakeReadPA {α:Type u} (unshift:VecUnshift) (p:α→Bool) (l:List α) (i:Nat) (hi:i<(l.takeWhile p).length) :
    (l.takeWhile p).rotGetOpt i=l.rotGetOpt i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    change i<(bif p a then a::l.takeWhile p else []).length at hi
    change (bif p a then a::l.takeWhile p else []).rotGetOpt i=(a::l).rotGetOpt i
    cases e:p a
    · rw [e] at hi
      exact False.elim (Nat.not_lt_zero _ hi)
    · rw [e] at hi
      cases i with
      | zero=>rfl
      | succ i=>exact ih i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi)))

theorem dwTakeComposeLenCF {α:Type u} (p q:α→Bool) (l:List α) :
    ((l.takeWhile q).takeWhile p).length=(l.takeWhile (fun a=>p a && q a)).length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change ((bif q a then a::l.takeWhile q else []).takeWhile p).length=(bif p a && q a then a::l.takeWhile (fun a=>p a && q a) else []).length
    cases hq:q a
    · cases hp:p a <;> rfl
    · cases hp:p a
      · change (bif p a then a::(l.takeWhile q).takeWhile p else []).length=0
        rw [hp]
        rfl
      · change (bif p a then a::(l.takeWhile q).takeWhile p else []).length=_
        rw [hp]
        exact congrArg Nat.succ ih
theorem dwTakeComposePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p q:α→Bool) (l:List α) :
    (l.takeWhile q).takeWhile p=l.takeWhile (fun a=>p a && q a) := by
  apply basicExtGetPA shift zero _ _ (dwTakeComposeLenCF p q l)
  intro i hi hj
  have hk:i<(l.takeWhile q).length:=Nat.lt_of_lt_of_le hi (dwTakeLenBoundCF p (l.takeWhile q))
  exact Option.some.inj ((rotGetSome _ i hi).symm.trans ((dwTakeReadPA unshift p _ i hi).trans ((dwTakeReadPA unshift q l i hk).trans ((dwTakeReadPA unshift _ l i hj).symm.trans (rotGetSome _ i hj)))))
theorem dwTakePredCF {α:Type u} (p q:α→Bool) (l:List α) :
    l.takeWhile (fun a=>p a && q a)=l.takeWhile (fun a=>p a ∧ q a) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (bif p a && q a then a::l.takeWhile (fun a=>p a && q a) else [])=(bif decide (p a=true ∧ q a=true) then a::l.takeWhile (fun a=>p a ∧ q a) else [])
    cases hp:p a <;> cases hq:q a
    · rfl
    · rfl
    · rfl
    · exact congrArg (List.cons a) ih
end Peanlib.ScopeListSum
