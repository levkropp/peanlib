namespace Peanlib.ScopeListSum
universe u v

theorem sigmaKeyMemPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) :
    a∈l.keys ↔ ∃ b:β a,Sigma.mk a b∈l := by
  change a∈l.map Sigma.fst ↔ _
  constructor
  · intro h
    obtain ⟨p,hp,e⟩:=(basicMapMemPA s us z Sigma.fst l a).mp h
    cases p with | mk k b=>cases e;exact ⟨b,hp⟩
  · intro h;obtain ⟨b,h⟩:=h
    exact (basicMapMemPA s us z Sigma.fst l a).mpr ⟨Sigma.mk a b,h,rfl⟩

theorem sigmaKeyBackPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) {p:Sigma β} {l:List (Sigma β)} (h:p∈l) : p.1∈l.keys := by
  cases p with | mk a b=>exact (sigmaKeyMemPA s us z a l).mpr ⟨b,h⟩

theorem sigmaKeyNoPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) :
    a∉l.keys ↔ ∀ b:β a,Sigma.mk a b∉l := by
  constructor
  · intro h b hb;exact h ((sigmaKeyMemPA s us z a l).mpr ⟨b,hb⟩)
  · intro h hk;obtain ⟨b,hb⟩:=(sigmaKeyMemPA s us z a l).mp hk;exact h b hb

theorem sigmaKeyNePA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) :
    a∉l.keys ↔ ∀ p:Sigma β,p∈l→ a≠p.1 := by
  constructor
  · intro h p hp e;exact h (e.symm ▸ sigmaKeyBackPA s us z hp)
  · intro h hk;obtain ⟨b,hb⟩:=(sigmaKeyMemPA s us z a l).mp hk;exact h ⟨a,b⟩ hb rfl

theorem sigmaNodupConsPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (p:Sigma β) (l:List (Sigma β)) :
    (p::l).NodupKeys ↔ p.1∉l.keys ∧ l.NodupKeys := nodupConsPA s us z p.1 l.keys

theorem sigmaNodupPairPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (l:List (Sigma β)) :
    l.NodupKeys ↔ List.Pairwise (fun p q:Sigma β=>p.1≠q.1) l := by
  induction l with
  | nil=>exact ⟨fun _=>.nil,fun _=>.nil⟩
  | cons p l ih=>
    constructor
    · intro h
      obtain ⟨no,rest⟩:=(sigmaNodupConsPA s us z p l).mp h
      exact .cons ((sigmaKeyNePA s us z p.1 l).mp no) (ih.mp rest)
    · intro h
      cases h with | cons hn ht=> exact (sigmaNodupConsPA s us z p l).mpr ⟨(sigmaKeyNePA s us z p.1 l).mpr hn,ih.mpr ht⟩

theorem sigmaKeyEqPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (strict:SortStrict) (l:List (Sigma β)) (nd:l.NodupKeys) {p q:Sigma β} (hp:p∈l) (hq:q∈l) (e:p.1=q.1) : p=q := by
  obtain ⟨i,ei⟩:=basicMemGetPA s z hp
  obtain ⟨j,ej⟩:=basicMemGetPA s z hq
  have il:i.val<l.keys.length:=(basicMapLengthCF Sigma.fst l).symm ▸ i.isLt
  have jl:j.val<l.keys.length:=(basicMapLengthCF Sigma.fst l).symm ▸ j.isLt
  have xi : l.keys.get ⟨i.val,il⟩=p.1 := (basicMapReadPA us Sigma.fst l i.val i.isLt il).symm.trans (congrArg Sigma.fst ei)
  have xj : l.keys.get ⟨j.val,jl⟩=q.1 := (basicMapReadPA us Sigma.fst l j.val j.isLt jl).symm.trans (congrArg Sigma.fst ej)
  have finEq:= (nodupInjectivePA s us z strict l.keys).mp nd (xi.trans (e.trans xj.symm))
  have vals:i.val=j.val:=congrArg (fun k:Fin l.keys.length=>k.val) finEq
  have ij:i=j:=Fin.eq_of_val_eq vals
  cases ij
  exact ei.symm.trans ej

theorem sigmaKeyMkEqPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (strict:SortStrict) (a:α) (b c:β a) (l:List (Sigma β)) (nd:l.NodupKeys) (hb:Sigma.mk a b∈l) (hc:Sigma.mk a c∈l) : b=c := by
  have e:=sigmaKeyEqPA s us z strict l nd hb hc rfl
  exact eq_of_heq (Sigma.mk.inj e).2

theorem sigmaSubMemCF {α:Type u} {l r:List α} (h:l.Sublist r) {a:α} (ha:a∈l) : a∈r := by
  induction h with
  | slnil=>exact False.elim (nomatch ha)
  | cons p h ih=>exact .tail _ (ih ha)
  | cons_cons p h ih=>cases ha with | head=>exact .head _ | tail _ hh=>exact .tail _ (ih hh)

theorem sigmaPairSubCF {α:Type u} {R:α→ α→ Prop} {l r:List α} (h:l.Sublist r) (pp:List.Pairwise R r) : List.Pairwise R l := by
  induction h with
  | slnil=>exact .nil
  | cons p h ih=>cases pp with | cons hq ht=>exact ih ht
  | cons_cons p h ih=>
    cases pp with
    | cons hq ht=>
      apply List.Pairwise.cons _ (ih ht)
      intro q hmem
      exact hq q (sigmaSubMemCF h hmem)

theorem sigmaKeySubPA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:List (Sigma β)} (h:l.Sublist r) (nd:r.NodupKeys) : l.NodupKeys :=
  (sigmaNodupPairPA s us z l).mpr (sigmaPairSubCF h ((sigmaNodupPairPA s us z r).mp nd))

theorem sigmaKeyAppendCF {α:Type u} {β:α→ Type v} (l r:List (Sigma β)) : (l++r).keys=l.keys++r.keys := by
  induction l with | nil=>rfl | cons p l ih=>exact congrArg (List.cons p.1) ih

theorem sigmaKeyMiddlePA {α:Type u} {β:α→ Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (p:Sigma β) (l r:List (Sigma β)) :
    (l++p::r).NodupKeys ↔ (p::(l++r)).NodupKeys := by
  change (l++p::r).keys.Nodup ↔ (p::(l++r)).keys.Nodup
  rw [sigmaKeyAppendCF]
  change (l.keys++p.1::r.keys).Nodup ↔ (p.1::(l++r).keys).Nodup
  rw [sigmaKeyAppendCF]
  exact nodupMiddlePA s us z p.1 l.keys r.keys

end Peanlib.ScopeListSum
