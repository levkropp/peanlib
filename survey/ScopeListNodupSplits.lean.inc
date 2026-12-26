namespace Peanlib.ScopeListSum
universe u v
theorem nodupLastMemCF {α:Type u} (l:List α) (h:l≠[]) : l.getLast h∈l := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>cases l with
    | nil=>exact List.Mem.head _
    | cons b l=>exact List.Mem.tail _ (ih (fun h=>nomatch h))
theorem nodupLastAppendCF {α:Type u} (l t:List α) (b:α) (h:l++b::t≠[]) :
    (l++b::t).getLast h=(b::t).getLast (fun h=>nomatch h) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases l with
    | nil=>rfl
    | cons c l=>exact ih (fun h=>nomatch h)
theorem nodupHeadLastPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (hne:l≠[]) (h:l.Nodup) :
    l.head hne=l.getLast hne↔∃ x,l=[x] := by
  cases l with
  | nil=>exact False.elim (hne rfl)
  | cons a l=>cases l with
    | nil=>exact ⟨fun _=>⟨a,rfl⟩,fun _=>rfl⟩
    | cons b l=>
      constructor
      · intro e
        have na:=((nodupConsPA shift unshift zero a (b::l)).mp h).1
        change a=(b::l).getLast (fun h=>nomatch h) at e
        exact False.elim (na (e.symm ▸ nodupLastMemCF (b::l) (fun h=>nomatch h)))
      · intro e;obtain ⟨x,ex⟩:=e
        exact nomatch ex
theorem nodupAppendAssocCF {α:Type u} (s l t:List α) : (s++l)++t=s++(l++t) := by
  induction s with
  | nil=>rfl
  | cons a s ih=>exact congrArg (List.cons a) ih
theorem nodupHeadSuffixPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (hs:l.IsSuffix t) (hne:t≠[]) (hm:t.head hne∈l) (hn:t.Nodup) : l=t := by
  obtain ⟨s,e⟩:=hs
  subst t
  cases s with
  | nil=>rfl
  | cons a s=>
    change a∈l at hm
    exact False.elim (((nodupAppendPA shift unshift zero (a::s) l).mp hn).2.2 (List.Mem.head _) hm)
theorem nodupLastPrefixPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (hs:l.IsPrefix t) (hne:t≠[]) (hm:t.getLast hne∈l) (hn:t.Nodup) : l=t := by
  obtain ⟨s,e⟩:=hs
  subst t
  cases s with
  | nil=>exact (nodupAppendNilCF l).symm
  | cons b s=>
    rw [nodupLastAppendCF l s b hne] at hm
    exact False.elim (((nodupAppendPA shift unshift zero l (b::s)).mp hn).2.2 hm (nodupLastMemCF (b::s) (fun h=>nomatch h)))
theorem nodupHeadInfixPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (hs:l.IsInfix t) (hne:t≠[]) (hm:t.head hne∈l) (hn:t.Nodup) : l.IsPrefix t := by
  obtain ⟨s,q,e⟩:=hs
  subst t
  cases s with
  | nil=>exact ⟨q,rfl⟩
  | cons a s=>
    change a∈l at hm
    have hn' : ((a::s)++(l++q)).Nodup:=nodupAppendAssocCF (a::s) l q ▸ hn
    exact False.elim (((nodupAppendPA shift unshift zero (a::s) (l++q)).mp hn').2.2 (List.Mem.head _) ((nodupAppendMemCF a l q).mpr (Or.inl hm)))
theorem nodupLastInfixPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (hs:l.IsInfix t) (hne:t≠[]) (hm:t.getLast hne∈l) (hn:t.Nodup) : l.IsSuffix t := by
  obtain ⟨s,q,e⟩:=hs
  subst t
  cases q with
  | nil=>exact ⟨s,(nodupAppendNilCF (s++l)).symm⟩
  | cons b q=>
    rw [nodupLastAppendCF (s++l) q b hne] at hm
    exact False.elim (((nodupAppendPA shift unshift zero (s++l) (b::q)).mp hn).2.2 ((nodupAppendMemCF _ s l).mpr (Or.inr hm)) (nodupLastMemCF (b::q) (fun h=>nomatch h)))
theorem nodupSublistMemCF {α:Type u} {l t:List α} (h:l.Sublist t) {a:α} (hm:a∈l) : a∈t := by
  induction h with
  | slnil=>exact nomatch hm
  | cons b h ih=>exact List.Mem.tail _ (ih hm)
  | cons_cons b h ih=>cases hm with
    | head=>exact List.Mem.head _
    | tail _ hm=>exact List.Mem.tail _ (ih hm)
theorem nodupSublistPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l t:List α} (hs:l.Sublist t) (h:t.Nodup) : l.Nodup := by
  induction hs with
  | slnil=>exact List.Pairwise.nil
  | @cons l t a hs ih=>exact ih ((nodupConsPA shift unshift zero a t).mp h).2
  | @cons_cons l t a hs ih=>
    obtain ⟨na,ht⟩:=(nodupConsPA shift unshift zero a t).mp h
    exact (nodupConsPA shift unshift zero a l).mpr ⟨fun hl=>na (nodupSublistMemCF hs hl),ih ht⟩
theorem nodupNilSublistCF {α:Type u} (l:List α) : ([]:List α).Sublist l := by
  induction l with
  | nil=>exact List.Sublist.slnil
  | cons a l ih=>exact List.Sublist.cons a ih
theorem nodupSingletonSublistCF {α:Type u} {l:List α} {a:α} (h:a∈l) : ([a]:List α).Sublist l := by
  induction h with
  | head l=>exact List.Sublist.cons_cons _ (nodupNilSublistCF l)
  | tail b h ih=>exact List.Sublist.cons b ih
theorem nodupNoDoublePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) : l.Nodup ↔ ∀ a,¬([a,a]:List α).Sublist l := by
  constructor
  · intro h a hs
    exact ((nodupConsPA shift unshift zero a [a]).mp (nodupSublistPA shift unshift zero hs h)).1 (List.Mem.head _)
  · intro h
    induction l with
    | nil=>exact List.Pairwise.nil
    | cons a l ih=>
      exact (nodupConsPA shift unshift zero a l).mpr ⟨fun hm=>h a (List.Sublist.cons_cons a (nodupSingletonSublistCF hm)),ih (fun a hs=>h a (List.Sublist.cons _ hs))⟩
theorem nodupForall2MemRightCF {α:Type u} {β:Type v} {r:α→β→Prop} {l:List α} {t:List β} (h:List.Forall₂ r l t) {b:β} (hb:b∈t) : ∃ a,a∈l ∧ r a b := by
  induction h with
  | nil=>exact nomatch hb
  | @cons a b l t hr ht ih=>cases hb with
    | head=>exact ⟨a,List.Mem.head _,hr⟩
    | tail _ hb=>obtain ⟨x,hx,h⟩:=ih hb;exact ⟨x,List.Mem.tail _ hx,h⟩
theorem nodupForall2MemLeftCF {α:Type u} {β:Type v} {r:α→β→Prop} {l:List α} {t:List β} (h:List.Forall₂ r l t) {a:α} (ha:a∈l) : ∃ b,b∈t ∧ r a b := by
  induction h with
  | nil=>exact nomatch ha
  | @cons a b l t hr ht ih=>cases ha with
    | head=>exact ⟨b,List.Mem.head _,hr⟩
    | tail _ ha=>obtain ⟨x,hx,h⟩:=ih ha;exact ⟨x,List.Mem.tail _ hx,h⟩
theorem nodupRelPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→β→Prop) (inj:Relator.BiUnique r)
    (l:List α) (t:List β) (h:List.Forall₂ r l t) : l.Nodup↔t.Nodup := by
  induction h with
  | nil=>exact ⟨fun _=>List.Pairwise.nil,fun _=>List.Pairwise.nil⟩
  | @cons a b l t hr ht ih=>
    constructor
    · intro h
      obtain ⟨na,hl⟩:=(nodupConsPA shift unshift zero a l).mp h
      apply (nodupConsPA shift unshift zero b t).mpr
      refine ⟨?_,ih.mp hl⟩
      intro hb
      obtain ⟨x,hx,hx'⟩:=nodupForall2MemRightCF ht hb
      exact na ((inj.1 hx' hr) ▸ hx)
    · intro h
      obtain ⟨nb,hl⟩:=(nodupConsPA shift unshift zero b t).mp h
      apply (nodupConsPA shift unshift zero a l).mpr
      refine ⟨?_,ih.mpr hl⟩
      intro ha
      obtain ⟨x,hx,hx'⟩:=nodupForall2MemLeftCF ht ha
      exact nb ((inj.2 hx' hr) ▸ hx)
end Peanlib.ScopeListSum
