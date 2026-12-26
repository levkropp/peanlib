namespace Peanlib.ScopeListSum
universe u v

def sigmaReplaceFn {α:Type u} {β:α→ Type v} [DecidableEq α] (a:α) (b:β a) (p:Sigma β) : Option (Sigma β) := if a=p.1 then some (Sigma.mk a b) else none

theorem sigmaReplaceAbsentPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) (h:∀ c:β a,Sigma.mk a c∉l) : List.kreplace a b l=l := by
  change l.lookmap (sigmaReplaceFn a b)=l
  have he:=lookmapCongrPA s us z (sigmaReplaceFn a b) (fun _=>none) l (fun p hp=>by
    unfold sigmaReplaceFn
    have no:a≠p.1 := (sigmaKeyNePA s us z a l).mp ((sigmaKeyNoPA s us z a l).mpr h) p hp
    rw [if_neg no])
  exact he.trans (lookmapIdPA s us z (fun _=>none) (fun _ _ h=>nomatch h) l)

theorem sigmaReplaceSelfPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (strict:SortStrict) (a:α) (b:β a) (l:List (Sigma β)) (nd:l.NodupKeys) (h:Sigma.mk a b∈l) : List.kreplace a b l=l := by
  change l.lookmap (sigmaReplaceFn a b)=l
  let g:=fun p:Sigma β=> if a=p.1 then some p else none
  have eq:=lookmapCongrPA s us z (sigmaReplaceFn a b) g l (fun p hp=>by
    unfold sigmaReplaceFn g
    by_cases e:a=p.1
    · rw [if_pos e,if_pos e]
      exact congrArg some (sigmaKeyEqPA s us z strict l nd h hp e)
    · rw [if_neg e,if_neg e])
  exact eq.trans (lookmapIdPA s us z g (fun p q h=>by
    dsimp [g] at h
    by_cases e:a=p.1
    · rw [if_pos e] at h;exact Option.some.inj h
    · rw [if_neg e] at h;exact nomatch h) l)

theorem sigmaReplaceKeysPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : (List.kreplace a b l).keys=l.keys := by
  change (l.lookmap (sigmaReplaceFn a b)).map Sigma.fst=l.map Sigma.fst
  apply lookmapMapPA s us z (sigmaReplaceFn a b) Sigma.fst _ l
  intro p q h
  change (if a=p.1 then some (Sigma.mk a b) else none)=some q at h
  by_cases e:a=p.1
  · rw [if_pos e] at h
    exact e.symm.trans (congrArg Sigma.fst (Option.some.inj h))
  · rw [if_neg e] at h;exact nomatch h

theorem sigmaReplaceNodupPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : (List.kreplace a b l).NodupKeys ↔ l.NodupKeys := by
  change (List.kreplace a b l).keys.Nodup↔l.keys.Nodup
  rw [sigmaReplaceKeysPA s us z a b l]

theorem sigmaUnionErasePA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l r:List (Sigma β)) : List.kunion (List.kerase a l) (List.kerase a r)=List.kerase a (List.kunion l r) := by
  induction l generalizing r with
  | nil=>rfl
  | cons p l ih=>
    by_cases e:a=p.1
    · rw [sigmaEraseHitCF a p l e]
      change List.kunion l (List.kerase a r)=List.kerase a (p::List.kunion l (List.kerase p.1 r))
      rw [sigmaEraseHitCF a p _ e,e]
    · rw [sigmaEraseMissCF a p l e]
      change p::List.kunion (List.kerase a l) (List.kerase p.1 (List.kerase a r))=List.kerase a (p::List.kunion l (List.kerase p.1 r))
      rw [sigmaEraseCommPA s us z a p.1 r,sigmaEraseMissCF a p _ e,ih]

theorem sigmaUnionPermPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:List (Sigma β)} (p:l.Perm r) (q:List (Sigma β)) : (List.kunion l q).Perm (List.kunion r q) := by
  induction p generalizing q with
  | nil=>exact List.Perm.refl _
  | cons a p ih=>exact .cons _ (ih (List.kerase a.1 q))
  | swap a b l=>
    change (b::a::List.kunion l (List.kerase a.1 (List.kerase b.1 q))).Perm (a::b::List.kunion l (List.kerase b.1 (List.kerase a.1 q)))
    rw [sigmaEraseCommPA s us z b.1 a.1 q]
    exact .swap _ _ _
  | trans p q' ihp ihq=>exact .trans (ihp q) (ihq q)
end Peanlib.ScopeListSum
