namespace Peanlib.ScopeListSum
universe u v

def SigmaFirst {α:Type u} {β:α→ Type v} (a:α) (b:β a) (l:List (Sigma β)) : Prop :=
  ∃ i:Fin l.length,l.get i=Sigma.mk a b ∧ ∀ j:Fin l.length,j.val<i.val→(l.get j).1≠a

theorem sigmaFirstZeroPA {α:Type u} {β:α→ Type v} (z:VecZero) (a:α) (b c:β a) (l:List (Sigma β)) : SigmaFirst a b (Sigma.mk a c::l) ↔ c=b := by
  constructor
  · intro h
    obtain ⟨i,hi,first⟩:=h
    obtain ⟨i,ib⟩:=i
    cases i with
    | zero=>exact eq_of_heq (Sigma.mk.inj hi).2
    | succ k=>
      let i0:Fin (Sigma.mk a c::l).length:=⟨0,(nLtIff _ _).mp (z l.length)⟩
      exact False.elim (first i0 ((nLtIff 0 (k+1)).mp (z k)) rfl)
  · intro e
    cases e
    exact ⟨⟨0,(nLtIff _ _).mp (z l.length)⟩,rfl,fun j h=>False.elim (Nat.not_lt_zero _ h)⟩

theorem sigmaFirstSkipPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (p:Sigma β) (l:List (Sigma β)) (e:p.1≠a) : SigmaFirst a b (p::l) ↔ SigmaFirst a b l := by
  constructor
  · intro h
    obtain ⟨i,hi,first⟩:=h
    obtain ⟨i,ib⟩:=i
    cases i with
    | zero=>exact False.elim (e (congrArg Sigma.fst hi))
    | succ k=>
      have hk:k<l.length:=(nLtIff _ _).mp (us l.length k ((nLtIff _ _).mpr ib))
      refine ⟨⟨k,hk⟩,hi,?_⟩
      intro j hj
      have hb:j.val+1<(p::l).length:=(nLtIff _ _).mp (s l.length j.val ((nLtIff _ _).mpr j.isLt))
      exact first ⟨j.val+1,hb⟩ ((nLtIff _ _).mp (s k j.val ((nLtIff _ _).mpr hj)))
  · intro h
    obtain ⟨i,hi,first⟩:=h
    have hb:i.val+1<(p::l).length:=(nLtIff _ _).mp (s l.length i.val ((nLtIff _ _).mpr i.isLt))
    refine ⟨⟨i.val+1,hb⟩,hi,?_⟩
    intro j hj
    obtain ⟨j,jb⟩:=j
    cases j with
    | zero=>exact e
    | succ k=>
      have hk:k<l.length:=(nLtIff _ _).mp (us l.length k ((nLtIff _ _).mpr jb))
      exact first ⟨k,hk⟩ ((nLtIff _ _).mp (us i.val k ((nLtIff _ _).mpr hj)))

theorem sigmaDlookupHitCF {α:Type u} {β:α→ Type v} [DecidableEq α] (a:α) (b:β a) (l:List (Sigma β)) : List.dlookup a (Sigma.mk a b::l)=some b := by
  change (if h:a=a then some (@Eq.recOn α a (fun x _=>β x) a h b) else List.dlookup a l)=_
  exact dif_pos rfl

theorem sigmaDlookupMissCF {α:Type u} {β:α→ Type v} [DecidableEq α] (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a≠p.1) : List.dlookup a (p::l)=List.dlookup a l := by
  cases p with | mk k b=>change (if e:k=a then some (Eq.recOn e b) else List.dlookup a l)=_;rw [dif_neg (fun e=>h e.symm)]

theorem sigmaDlookupFirstPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : List.dlookup a l=some b ↔ SigmaFirst a b l := by
  induction l with
  | nil=>exact ⟨(fun h=>nomatch h),(fun ⟨i,_,_⟩=>Fin.elim0 i)⟩
  | cons p l ih=>
    cases p with | mk k c=>
      by_cases e:k=a
      · cases e;rw [sigmaDlookupHitCF]
        exact (⟨Option.some.inj,congrArg some⟩ : some c=some b↔c=b).trans (sigmaFirstZeroPA z a b c l).symm
      · rw [sigmaDlookupMissCF a (Sigma.mk k c) l (fun e'=>e e'.symm)]
        exact ih.trans (sigmaFirstSkipPA s us z a b (Sigma.mk k c) l e).symm

theorem sigmaLookupHeadFirstPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : (List.lookupAll a l).head?=some b ↔ SigmaFirst a b l := by
  induction l with
  | nil=>exact ⟨(fun h=>nomatch h),(fun ⟨i,_,_⟩=>Fin.elim0 i)⟩
  | cons p l ih=>
    cases p with | mk k c=>
      by_cases e:k=a
      · cases e;rw [sigmaLookupHitCF]
        exact (⟨Option.some.inj,congrArg some⟩ : some c=some b↔c=b).trans (sigmaFirstZeroPA z a b c l).symm
      · rw [sigmaLookupMissCF a (Sigma.mk k c) l (fun e'=>e e'.symm)]
        exact ih.trans (sigmaFirstSkipPA s us z a b (Sigma.mk k c) l e).symm

theorem sigmaOptionSomeExtCF {α:Type u} (x y:Option α) (h:∀ a,x=some a↔y=some a) : x=y := by
  cases x with
  | none=>cases y with | none=>rfl | some b=>exact False.elim (nomatch ((h b).mpr rfl))
  | some a=>exact ((h a).mp rfl).symm

theorem sigmaHeadLookupPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : (List.lookupAll a l).head?=List.dlookup a l := by
  apply sigmaOptionSomeExtCF
  intro b
  exact (sigmaLookupHeadFirstPA s us z a b l).trans (sigmaDlookupFirstPA s us z a b l).symm

theorem sigmaDlookupHitPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : List.dlookup a (Sigma.mk a b::l)=some b :=
  (sigmaDlookupFirstPA s us z a b _).mpr ((sigmaFirstZeroPA z a b b l).mpr rfl)

theorem sigmaDlookupMissPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (p:Sigma β) (l:List (Sigma β)) (e:a≠p.1) : List.dlookup a (p::l)=List.dlookup a l := by
  apply sigmaOptionSomeExtCF
  intro b
  exact (sigmaDlookupFirstPA s us z a b (p::l)).trans ((sigmaFirstSkipPA s us z a b p l (fun h=>e h.symm)).trans (sigmaDlookupFirstPA s us z a b l).symm)

theorem sigmaMapAppendIndexPA {α:Type u} {β:Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (o:BasicOutside) (f:α→ β) (l r:List α) : (l++r).map f=l.map f++r.map f := by
  have len:(List.map f (l++r)).length=(l.map f++r.map f).length := (basicMapLengthCF f (l++r)).trans ((rotAppendLen l r).trans ((congrArg₂ Nat.add (basicMapLengthCF f l) (basicMapLengthCF f r)).symm.trans (rotAppendLen (l.map f) (r.map f)).symm))
  apply basicExtGetPA s z _ _ len
  intro i hi hj
  have hr:i<(l++r).length := basicMapLengthCF f (l++r) ▸ hi
  have source:=basicMapReadPA us f (l++r) i hr hi
  by_cases h:i<l.length
  · have hm:i<(l.map f).length:=(basicMapLengthCF f l).symm ▸ h
    have el:(l++r).get ⟨i,hr⟩=l.get ⟨i,h⟩ := Option.some.inj ((rotGetSome (l++r) i hr).symm.trans ((rotGetAppendLeft l r i h).trans (rotGetSome l i h)))
    have em:(l.map f++r.map f).get ⟨i,hj⟩=(l.map f).get ⟨i,hm⟩ := Option.some.inj ((rotGetSome (l.map f++r.map f) i hj).symm.trans ((rotGetAppendLeft (l.map f) (r.map f) i hm).trans (rotGetSome (l.map f) i hm)))
    exact source.symm.trans ((congrArg f el).trans ((basicMapReadPA us f l i h hm).trans em.symm))
  · have hle:l.length≤i:=(nLeIff _ _).mp (o _ _ (fun h'=>h ((nLtIff _ _).mp h')))
    obtain ⟨j,e⟩:=Nat.le.dest hle
    have hlt:l.length+j<l.length+r.length := (rotAppendLen l r) ▸ (e.symm ▸ hr)
    have hb:j<r.length:=Nat.lt_of_add_lt_add_left hlt
    have hm:j<(r.map f).length:=(basicMapLengthCF f r).symm ▸ hb
    have el:(l++r).get ⟨i,hr⟩=r.get ⟨j,hb⟩ := Option.some.inj ((rotGetSome (l++r) i hr).symm.trans ((e ▸ rotGetAppendAt l r j).trans (rotGetSome r j hb)))
    have e':(l.map f).length+j=i:=(congrArg (fun k=>k+j) (basicMapLengthCF f l)).trans e
    have em:(l.map f++r.map f).get ⟨i,hj⟩=(r.map f).get ⟨j,hm⟩ := Option.some.inj ((rotGetSome (l.map f++r.map f) i hj).symm.trans ((e' ▸ rotGetAppendAt (l.map f) (r.map f) j).trans (rotGetSome (r.map f) j hm)))
    exact source.symm.trans ((congrArg f el).trans ((basicMapReadPA us f r j hb hm).trans em.symm))
end Peanlib.ScopeListSum
