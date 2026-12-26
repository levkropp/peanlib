namespace Peanlib.ScopeListSum
universe u v

theorem sigmaEraseHitCF {α:Type u} {β:α→ Type v} [DecidableEq α] (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a=p.1) : List.kerase a (p::l)=l := by
  change (bif decide (a=p.1) then l else p::List.kerase a l)=l
  rw [decide_eq_true h];rfl

theorem sigmaEraseMissCF {α:Type u} {β:α→ Type v} [DecidableEq α] (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a≠p.1) : List.kerase a (p::l)=p::List.kerase a l := by
  change (bif decide (a=p.1) then l else p::List.kerase a l)=p::List.kerase a l
  rw [decide_eq_false h];rfl

theorem sigmaEraseEmbPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : basicEmbeddingCF (List.kerase a l) l := by
  induction l with
  | nil=>exact basicSubToEmbedPA s us z List.Sublist.slnil
  | cons p l ih=>
    by_cases e:a=p.1
    · rw [sigmaEraseHitCF a p l e]
      exact basicEmbeddingSkipPA s l l p ⟨id,fun _ _ h=>h,fun _=>rfl⟩
    · rw [sigmaEraseMissCF a p l e]
      exact basicEmbeddingKeepPA s us z p _ _ ih

theorem sigmaEraseSubPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : (List.kerase a l).Sublist l := basicEmbedToSubPA s us z _ _ (sigmaEraseEmbPA s us z a l)

theorem sigmaEraseSplitPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) (h:a∈l.keys) :
    ∃ (b:β a) (pre suf:List (Sigma β)),a∉pre.keys∧l=pre++Sigma.mk a b::suf∧List.kerase a l=pre++suf := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons p l ih=>
    by_cases e:a=p.1
    · cases p with
      | mk k b=>cases e;exact ⟨b,[],l,(fun h=>nomatch h),rfl,sigmaEraseHitCF _ _ _ rfl⟩
    · have ht:a∈l.keys := by
        change a∈p.1::l.keys at h
        cases (basicConsMemPA s us z a p.1 l.keys).mp h with | inl x=>exact False.elim (e x) | inr x=>exact x
      obtain ⟨b,pre,suf,hn,el,ee⟩:=ih ht
      refine ⟨b,p::pre,suf,?_,congrArg (List.cons p) el, (sigmaEraseMissCF a p l e).trans (congrArg (List.cons p) ee)⟩
      intro hh
      cases (basicConsMemPA s us z a p.1 pre.keys).mp hh with | inl ex=>exact e ex | inr hh=>exact hn hh

theorem sigmaEraseAppendLeftPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l r:List (Sigma β)) (h:a∈l.keys) : List.kerase a (l++r)=List.kerase a l++r := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons p l ih=>
    by_cases e:a=p.1
    · exact (sigmaEraseHitCF a p (l++r) e).trans (congrArg (fun t=>t++r) (sigmaEraseHitCF a p l e).symm)
    · have ht:a∈l.keys := by
        change a∈p.1::l.keys at h
        cases (basicConsMemPA s us z a p.1 l.keys).mp h with | inl ex=>exact False.elim (e ex) | inr ht=>exact ht
      change List.kerase a (p::(l++r))=List.kerase a (p::l)++r
      rw [sigmaEraseMissCF a p (l++r) e,sigmaEraseMissCF a p l e]
      exact congrArg (List.cons p) (ih ht)

theorem sigmaEraseAppendRightPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l r:List (Sigma β)) (h:a∉l.keys) : List.kerase a (l++r)=l++List.kerase a r := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    have no:a≠p.1:=fun e=>h ((basicConsMemPA s us z a p.1 l.keys).mpr (Or.inl e))
    have nt:a∉l.keys:=fun e=>h ((basicConsMemPA s us z a p.1 l.keys).mpr (Or.inr e))
    change List.kerase a (p::(l++r))=p::(l++List.kerase a r)
    rw [sigmaEraseMissCF a p (l++r) no]
    exact congrArg (List.cons p) (ih nt)

theorem sigmaLookupHitCF {α:Type u} {β:α→ Type v} [DecidableEq α] (a:α) (b:β a) (l:List (Sigma β)) : List.lookupAll a (Sigma.mk a b::l)=b::List.lookupAll a l := by
  change (if h:a=a then (@Eq.recOn α a (fun x _=>β x) a h b)::List.lookupAll a l else List.lookupAll a l)=_
  exact dif_pos rfl

theorem sigmaLookupMissCF {α:Type u} {β:α→ Type v} [DecidableEq α] (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a≠p.1) : List.lookupAll a (p::l)=List.lookupAll a l := by
  cases p with | mk k b=>change (if e:k=a then Eq.recOn e b::List.lookupAll a l else List.lookupAll a l)=_;rw [dif_neg (fun e=>h e.symm)]

theorem sigmaLookupEmbPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : basicEmbeddingCF ((List.lookupAll a l).map (Sigma.mk a)) l := by
  induction l with
  | nil=>exact basicSubToEmbedPA s us z List.Sublist.slnil
  | cons p l ih=>
    cases p with
    | mk k b=>
      by_cases e:k=a
      · cases e
        rw [sigmaLookupHitCF]
        exact basicEmbeddingKeepPA s us z (Sigma.mk a b) _ _ ih
      · rw [sigmaLookupMissCF a (Sigma.mk k b) l (fun e'=>e e'.symm)]
        exact basicEmbeddingSkipPA s _ _ (Sigma.mk k b) ih

theorem sigmaLookupSubPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : ((List.lookupAll a l).map (Sigma.mk a)).Sublist l := basicEmbedToSubPA s us z _ _ (sigmaLookupEmbPA s us z a l)

theorem sigmaLookupMemPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : b∈List.lookupAll a l ↔ Sigma.mk a b∈l := by
  constructor
  · intro h
    exact sigmaSubMemCF (sigmaLookupSubPA s us z a l) ((basicMapMemPA s us z (Sigma.mk a) _ _).mpr ⟨b,h,rfl⟩)
  · intro h
    induction l with
    | nil=>exact False.elim (nomatch h)
    | cons p l ih=>
      cases p with | mk k c=>
        by_cases e:k=a
        · cases e
          rw [sigmaLookupHitCF]
          cases (basicConsMemPA s us z (Sigma.mk a b) (Sigma.mk a c) l).mp h with
          | inl eq=>exact (basicConsMemPA s us z b c _).mpr (Or.inl (eq_of_heq (Sigma.mk.inj eq).2))
          | inr ht=>exact (basicConsMemPA s us z b c _).mpr (Or.inr (ih ht))
        · rw [sigmaLookupMissCF a (Sigma.mk k c) l (fun e'=>e e'.symm)]
          cases (basicConsMemPA s us z (Sigma.mk a b) (Sigma.mk k c) l).mp h with
          | inl eq=>exact False.elim (e (congrArg Sigma.fst eq).symm)
          | inr ht=>exact ih ht

theorem sigmaEraseAbsentPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) (h:a∉l.keys) : List.kerase a l=l := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    have no:a≠p.1:=fun e=>h ((basicConsMemPA s us z a p.1 l.keys).mpr (Or.inl e))
    have nt:a∉l.keys:=fun e=>h ((basicConsMemPA s us z a p.1 l.keys).mpr (Or.inr e))
    exact (sigmaEraseMissCF a p l no).trans (congrArg (List.cons p) (ih nt))

theorem sigmaEraseKeySubsetPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a b:α) (l:List (Sigma β)) (h:b∈(List.kerase a l).keys) : b∈l.keys := by
  obtain ⟨c,hc⟩:=(sigmaKeyMemPA s us z b _).mp h
  exact (sigmaKeyMemPA s us z b l).mpr ⟨c,sigmaSubMemCF (sigmaEraseSubPA s us z a l) hc⟩

def sigmaDecMemCF {α:Type u} [DecidableEq α] (a:α) : (l:List α)→ Decidable (a∈l)
  | []=>isFalse (fun h=>nomatch h)
  | b::l=>match (inferInstance:Decidable (a=b)) with
    | isTrue e=>isTrue (e ▸ List.Mem.head l)
    | isFalse e=>match sigmaDecMemCF a l with
      | isTrue h=>isTrue (.tail _ h)
      | isFalse h=>isFalse (fun x=>by cases x with | head=>exact e rfl | tail _ x=>exact h x)

theorem sigmaEraseCommPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a b:α) (l:List (Sigma β)) : List.kerase b (List.kerase a l)=List.kerase a (List.kerase b l) := by
  by_cases e:a=b
  · cases e;rfl
  letI : Decidable (a∈l.keys):=sigmaDecMemCF a l.keys
  by_cases ha:a∈l.keys
  · letI : Decidable (b∈l.keys):=sigmaDecMemCF b l.keys
    by_cases hb:b∈l.keys
    · obtain ⟨c,pre,suf,na,eq,er⟩:=sigmaEraseSplitPA s us z a l ha
      subst l
      rw [er]
      letI : Decidable (b∈pre.keys):=sigmaDecMemCF b pre.keys
      by_cases hp:b∈pre.keys
      · rw [sigmaEraseAppendLeftPA s us z b pre suf hp,sigmaEraseAppendLeftPA s us z b pre (Sigma.mk a c::suf) hp]
        have na':a∉(List.kerase b pre).keys:=fun h=>na (sigmaEraseKeySubsetPA s us z b a pre h)
        rw [sigmaEraseAppendRightPA s us z a (List.kerase b pre) (Sigma.mk a c::suf) na',sigmaEraseHitCF a (Sigma.mk a c) suf rfl]
      · rw [sigmaEraseAppendRightPA s us z b pre suf hp,sigmaEraseAppendRightPA s us z b pre (Sigma.mk a c::suf) hp,sigmaEraseMissCF b (Sigma.mk a c) suf (fun x=>e x.symm)]
        rw [sigmaEraseAppendRightPA s us z a pre (Sigma.mk a c::List.kerase b suf) na,sigmaEraseHitCF a (Sigma.mk a c) (List.kerase b suf) rfl]
    · rw [sigmaEraseAbsentPA s us z b l hb,sigmaEraseAbsentPA s us z b (List.kerase a l) (fun h=>hb (sigmaEraseKeySubsetPA s us z a b l h))]
  · rw [sigmaEraseAbsentPA s us z a l ha,sigmaEraseAbsentPA s us z a (List.kerase b l) (fun h=>ha (sigmaEraseKeySubsetPA s us z b a l h))]
end Peanlib.ScopeListSum
