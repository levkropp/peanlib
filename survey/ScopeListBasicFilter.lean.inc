namespace Peanlib.ScopeListSum
universe u v
theorem basicFilterConsCF {α:Type u} (p:α→Bool) (a:α) (l:List α) : (a::l).filter p=bif p a then a::l.filter p else l.filter p := rfl
theorem basicFilterMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Bool) (a:α) (l:List α) :
    a∈l.filter p↔a∈l ∧ p a=true := by
  induction l with
  | nil=>exact ⟨fun h=>(nomatch h),fun h=>nomatch h.1⟩
  | cons b l ih=>
    rw [basicFilterConsCF]
    cases e:p b with
    | false=>
      constructor
      · intro h;obtain ⟨hm,he⟩:=ih.mp h
        exact ⟨(basicConsMemPA shift unshift zero a b l).mpr (Or.inr hm),he⟩
      · intro h
        cases (basicConsMemPA shift unshift zero a b l).mp h.1 with
        | inl eq=>exact False.elim (Bool.noConfusion (e.symm.trans (eq ▸ h.2)))
        | inr hx=>exact ih.mpr ⟨hx,h.2⟩
    | true=>
      constructor
      · intro h
        cases (basicConsMemPA shift unshift zero a b (l.filter p)).mp h with
        | inl eq=>exact ⟨(basicConsMemPA shift unshift zero a b l).mpr (Or.inl eq),eq.symm ▸ e⟩
        | inr h=>exact ⟨(basicConsMemPA shift unshift zero a b l).mpr (Or.inr (ih.mp h).1),(ih.mp h).2⟩
      · intro h
        apply (basicConsMemPA shift unshift zero a b (l.filter p)).mpr
        cases (basicConsMemPA shift unshift zero a b l).mp h.1 with
        | inl eq=>exact Or.inl eq
        | inr hm=>exact Or.inr (ih.mpr ⟨hm,h.2⟩)
theorem basicFilterCongrPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p q:α→Bool) (l:List α) (h:∀ a∈l,p a=q a) : l.filter p=l.filter q := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have he:=h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))
    have ht:=ih (fun b hb=>h b ((basicConsMemPA shift unshift zero b a l).mpr (Or.inr hb)))
    rw [basicFilterConsCF,basicFilterConsCF,he,ht]
theorem basicFilterAllPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Bool) (l:List α) (h:∀ a∈l,p a=true) : l.filter p=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have he:=h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))
    have ht:=ih (fun b hb=>h b ((basicConsMemPA shift unshift zero b a l).mpr (Or.inr hb)))
    rw [basicFilterConsCF,he]
    exact congrArg (List.cons a) ht
theorem basicFilterFalsePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Bool) (l:List α) (h:∀ a∈l,p a=false) : l.filter p=[] := by
  cases e:l.filter p with
  | nil=>rfl
  | cons a t=>
    have hm:a∈l.filter p:=e.symm ▸ List.Mem.head _
    obtain ⟨ha,he⟩:=(basicFilterMemPA shift unshift zero p a l).mp hm
    exact False.elim (Bool.noConfusion ((h a ha).symm.trans he))
theorem basicFilterSingletonPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Bool) (a:α) : [a].filter p=(bif p a then [a] else []) := by
  cases e:p a with
  | false=>exact basicFilterFalsePA shift unshift zero p [a] (fun b hb=>((basicSingletonMemPA shift unshift zero b a).mp hb).symm ▸ e)
  | true=>exact basicFilterAllPA shift unshift zero p [a] (fun b hb=>((basicSingletonMemPA shift unshift zero b a).mp hb).symm ▸ e)
theorem basicFilterFoldPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Bool) (l:List α) :
    l.filter p=l.foldr (fun a out=>bif p a then a::out else out) [] := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (bif p a then a::l.filter p else l.filter p)=(bif p a then a::l.foldr (fun a out=>bif p a then a::out else out) [] else l.foldr (fun a out=>bif p a then a::out else out) [])
    cases e:p a with
    | false=>exact ih
    | true=>
      have eLen:(a::l.filter p).length=(a::l.foldr (fun a out=>bif p a then a::out else out) []).length:=congrArg (fun t=>t.length+1) ih
      apply basicExtGetPA shift zero _ _ eLen
      intro i hi hj
      cases i with
      | zero=>rfl
      | succ i=>
        have h1:i<(l.filter p).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))
        have h2:i<(l.foldr (fun a out=>bif p a then a::out else out) []).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
        exact basicGetEqualCF _ _ ih i h1 h2
theorem basicFilterMonoPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p q:α→Bool) (l:List α) (h:∀ a∈l,p a=true→q a=true) : (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil=>exact List.Sublist.slnil
  | cons a l ih=>
    have hp:=h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))
    have hi:=ih (fun b hb=>h b ((basicConsMemPA shift unshift zero b a l).mpr (Or.inr hb)))
    rw [basicFilterConsCF,basicFilterConsCF]
    cases e:p a with
    | true=>rw [hp e];exact List.Sublist.cons_cons _ hi
    | false=>cases e':q a with
      | true=>exact List.Sublist.cons _ hi
      | false=>exact hi
theorem basicFilterComposePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p q:α→Bool) (l:List α) : (l.filter q).filter p=l.filter (fun a=>q a && p a) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [basicFilterConsCF,basicFilterConsCF]
    cases e:q a with
    | false=>exact ih
    | true=>
      change (a::l.filter q).filter p=bif p a then a::l.filter (fun a=>q a && p a) else l.filter (fun a=>q a && p a)
      rw [basicFilterConsCF]
      cases e':p a with
      | false=>exact ih
      | true=>
        have el:(a::(l.filter q).filter p).length=(a::l.filter (fun a=>q a && p a)).length:=congrArg (fun t=>t.length+1) ih
        apply basicExtGetPA shift zero _ _ el
        intro i hi hj
        cases i with
        | zero=>rfl
        | succ i=>
          have h1:i<((l.filter q).filter p).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))
          have h2:i<(l.filter (fun a=>q a && p a)).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
          exact basicGetEqualCF _ _ ih i h1 h2
theorem basicFilterCommPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p q:α→Bool) (l:List α) : (l.filter q).filter p=(l.filter p).filter q :=
  (basicFilterComposePA shift unshift zero p q l).trans ((basicFilterCongrPA shift unshift zero _ _ l (fun _ _=>Bool.and_comm _ _)).trans (basicFilterComposePA shift unshift zero q p l).symm)
theorem basicMapFilterOnPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (p:α→Bool) (q:β→Bool) (l:List α) (h:∀ a∈l,p a=q (f a)) :
    (l.filter p).map f=(l.map f).filter q := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have e:=h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))
    have ht:=ih (fun b hb=>h b ((basicConsMemPA shift unshift zero b a l).mpr (Or.inr hb)))
    rw [basicFilterConsCF]
    change (bif p a then a::l.filter p else l.filter p).map f=(f a::l.map f).filter q
    rw [basicFilterConsCF,e]
    cases e':q (f a) with
    | false=>exact ht
    | true=>exact congrArg (List.cons (f a)) ht
theorem basicMapFilterPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (p:α→Bool) (inj:Function.Injective f) (l:List α) [DecidablePred (fun b=>∃ a,p a=true ∧ f a=b)] :
    (l.filter p).map f=(l.map f).filter (fun b=>decide (∃ a,p a=true ∧ f a=b)) := by
  apply basicMapFilterOnPA shift unshift zero f p _ l
  intro a ha
  cases e:p a with
  | true=>exact (decide_eq_true ⟨a,e,rfl⟩).symm
  | false=>exact (decide_eq_false (fun ⟨b,hb,he⟩=>Bool.noConfusion (e.symm.trans ((inj he) ▸ hb)))).symm
end Peanlib.ScopeListSum
