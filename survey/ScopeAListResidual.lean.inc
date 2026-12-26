namespace Peanlib.ScopeListSum
universe u v

theorem sigmaListErasePrefixPA {α:Type u} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l r:List α) (h:a∉l) : (l++r).erase a=l++r.erase a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have n:a≠b:=fun e=>h ((basicConsMemPA s us z a b l).mpr (Or.inl e))
    have nt:a∉l:=fun hm=>h ((basicConsMemPA s us z a b l).mpr (Or.inr hm))
    have bf:(b==a)=false:=by cases e:b==a with | false=>rfl | true=>exact False.elim (n (eq_of_beq e).symm)
    change (match b==a with | true=>l++r | false=>b::(l++r).erase a)=_
    rw [bf]
    exact congrArg (List.cons b) (ih nt)

theorem sigmaListEraseAbsentPA {α:Type u} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List α) (h:a∉l) : l.erase a=l := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have n:a≠b:=fun e=>h ((basicConsMemPA s us z a b l).mpr (Or.inl e))
    have nt:a∉l:=fun hm=>h ((basicConsMemPA s us z a b l).mpr (Or.inr hm))
    have bf:(b==a)=false:=by cases e:b==a with | false=>rfl | true=>exact False.elim (n (eq_of_beq e).symm)
    change (match b==a with | true=>l | false=>b::l.erase a)=_
    rw [bf];exact congrArg (List.cons b) (ih nt)

theorem sigmaEraseKeysProjectPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : (List.kerase a l).keys=l.keys.erase a := by
  letI : Decidable (a∈l.keys):=sigmaDecMemCF a l.keys
  by_cases h:a∈l.keys
  · obtain ⟨b,pre,suf,hn,e,er⟩:=sigmaEraseSplitPA s us z a l h
    subst l
    rw [er,sigmaKeyAppendCF,sigmaKeyAppendCF]
    change pre.keys++suf.keys=(pre.keys++a::suf.keys).erase a
    rw [sigmaListErasePrefixPA s us z a pre.keys (a::suf.keys) hn]
    have head:(a::suf.keys).erase a=suf.keys:=by
      change (match a==a with | true=>suf.keys | false=>a::suf.keys.erase a)=_
      rw [beq_self_eq_true]
    rw [head]
  · rw [sigmaEraseAbsentPA s us z a l h,sigmaListEraseAbsentPA s us z a l.keys h]

theorem alistMemPermPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) {a:α} {l r:AList β} (p:l.entries.Perm r.entries) : a∈l ↔ a∈r := by
  change a∈l.entries.keys↔a∈r.entries.keys
  have q:=sigmaPermMapCF Sigma.fst p
  exact ⟨sigmaPermMemPA s us z q,sigmaPermMemPA s us z q.symm⟩

theorem alistKeysSubsetPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:AList β} (h:l.entries⊆r.entries) : l.keys⊆r.keys := by
  intro a ha
  obtain ⟨b,hb⟩:=(sigmaKeyMemPA s us z a l.entries).mp ha
  exact (sigmaKeyMemPA s us z a r.entries).mpr ⟨b,h hb⟩

theorem alistReplaceKeysPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:AList β) : (List.kreplace a b l.entries).keys=l.keys :=
  sigmaReplaceKeysPA s us z a b l.entries

theorem alistEraseKeysPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:AList β) : (List.kerase a l.entries).keys=l.keys.erase a :=
  sigmaEraseKeysProjectPA s us z a l.entries

theorem alistInsertKeysPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:AList β) : (Sigma.mk a b::List.kerase a l.entries).keys=a::l.keys.erase a :=
  congrArg (List.cons a) (alistEraseKeysPA s us z a l)
end Peanlib.ScopeListSum
