namespace Peanlib.ScopeListSum
universe u v

theorem sigmaFirstExistsPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) (h:a∈l.keys) : ∃ b:β a,SigmaFirst a b l := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons p l ih=>
    cases p with | mk k b=>
      by_cases e:k=a
      · cases e;exact ⟨b,(sigmaFirstZeroPA z a b b l).mpr rfl⟩
      · have ht:a∈l.keys := by
          change a∈k::l.keys at h
          cases (basicConsMemPA s us z a k l.keys).mp h with | inl h=>exact False.elim (e h.symm) | inr h=>exact h
        obtain ⟨c,hc⟩:=ih ht
        exact ⟨c,(sigmaFirstSkipPA s us z a c (Sigma.mk k b) l e).mpr hc⟩

theorem sigmaEraseAtFirstPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) (i:Fin l.length) (hit:(l.get i).1=a) (first:∀ j:Fin l.length,j.val<i.val→(l.get j).1≠a) : List.kerase a l=l.eraseIdx i.val := by
  induction l with
  | nil=>exact Fin.elim0 i
  | cons p l ih=>
    obtain ⟨n,h⟩:=i
    cases n with
    | zero=>exact sigmaEraseHitCF a p l hit.symm
    | succ n=>
      let i0:Fin (p::l).length:=⟨0,(nLtIff 0 (l.length+1)).mp (z l.length)⟩
      have miss:a≠p.1:=fun e=>first i0 ((nLtIff 0 (n+1)).mp (z n)) e.symm
      have hn:n<l.length:=(nLtIff _ _).mp (us l.length n ((nLtIff _ _).mpr h))
      have hf:∀ j:Fin l.length,j.val<n→(l.get j).1≠a := fun j hj=>
        first ⟨j.val+1,(nLtIff _ _).mp (s l.length j.val ((nLtIff _ _).mpr j.isLt))⟩ ((nLtIff _ _).mp (s n j.val ((nLtIff _ _).mpr hj)))
      exact (sigmaEraseMissCF a p l miss).trans (congrArg (List.cons p) (ih ⟨n,hn⟩ hit hf))

theorem sigmaEraseConsHitPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a=p.1) : List.kerase a (p::l)=l :=
  sigmaEraseAtFirstPA s us z a (p::l) ⟨0,(nLtIff 0 (l.length+1)).mp (z l.length)⟩ h.symm (fun j h=>False.elim (Nat.not_lt_zero _ h))

theorem sigmaEraseConsMissPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (p:Sigma β) (l:List (Sigma β)) (e:a≠p.1) : List.kerase a (p::l)=p::List.kerase a l := by
  letI : Decidable (a∈l.keys):=sigmaDecMemCF a l.keys
  by_cases h:a∈l.keys
  · obtain ⟨b,i,eq,fp⟩:=sigmaFirstExistsPA s us z a l h
    have hit: (l.get i).1=a:=congrArg Sigma.fst eq
    have et:=sigmaEraseAtFirstPA s us z a l i hit fp
    let j:Fin (p::l).length:=⟨i.val+1,(nLtIff _ _).mp (s l.length i.val ((nLtIff _ _).mpr i.isLt))⟩
    have fj:∀ k:Fin (p::l).length,k.val<j.val→((p::l).get k).1≠a := by
      intro k hk;obtain ⟨k,kb⟩:=k
      cases k with
      | zero=>exact fun h=>e h.symm
      | succ k=>exact fp ⟨k,(nLtIff _ _).mp (us l.length k ((nLtIff _ _).mpr kb))⟩ ((nLtIff _ _).mp (us i.val k ((nLtIff _ _).mpr hk)))
    exact (sigmaEraseAtFirstPA s us z a (p::l) j hit fj).trans (congrArg (List.cons p) et.symm)
  · have no:a∉(p::l).keys:=fun h'=>((basicConsMemPA s us z a p.1 l.keys).mp h').elim e h
    exact (sigmaEraseAbsentPA s us z a (p::l) no).trans (congrArg (List.cons p) (sigmaEraseAbsentPA s us z a l h).symm)

abbrev SigmaHit {α:Type u} {β:α→ Type v} (a:α) (l:List (Sigma β)) := {i:Fin l.length // (l.get i).1=a}

def sigmaHitVal {α:Type u} {β:α→ Type v} (a:α) (l:List (Sigma β)) (i:SigmaHit a l) : β a := cast (congrArg β i.2) (l.get i.1).2

def sigmaHitShift {α:Type u} {β:α→ Type v} (s:VecShift) (a:α) (p:Sigma β) (l:List (Sigma β)) (i:SigmaHit a l) : SigmaHit a (p::l) :=
  ⟨⟨i.1.val+1,(nLtIff _ _).mp (s l.length i.1.val ((nLtIff _ _).mpr i.1.isLt))⟩,i.2⟩

def sigmaHitZero {α:Type u} {β:α→ Type v} (z:VecZero) (a:α) (p:Sigma β) (l:List (Sigma β)) (h:p.1=a) : SigmaHit a (p::l) :=
  ⟨⟨0,(nLtIff _ _).mp (z l.length)⟩,h⟩

def sigmaHitIndexes {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (z:VecZero) (a:α) : (l:List (Sigma β))→ List (SigmaHit a l)
  | []=>[]
  | p::l=>if h:p.1=a then sigmaHitZero z a p l h::(sigmaHitIndexes s z a l).map (sigmaHitShift s a p l)
          else (sigmaHitIndexes s z a l).map (sigmaHitShift s a p l)

theorem sigmaHitMapShiftCF {α:Type u} {β:α→ Type v} (s:VecShift) (a:α) (p:Sigma β) (l:List (Sigma β)) (is:List (SigmaHit a l)) :
    (is.map (sigmaHitShift s a p l)).map (sigmaHitVal a (p::l))=is.map (sigmaHitVal a l) := by
  induction is with | nil=>rfl | cons i is ih=>exact congrArg (List.cons (sigmaHitVal a l i)) ih

theorem sigmaLookupsTracePA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (z:VecZero) (a:α) (l:List (Sigma β)) :
    List.lookupAll a l=(sigmaHitIndexes s z a l).map (sigmaHitVal a l) := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    cases p with | mk k b=>
      by_cases h:k=a
      · cases h
        rw [sigmaLookupHitCF]
        change b::List.lookupAll a l=(if h:a=a then sigmaHitZero z a (Sigma.mk a b) l h::(sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l) else (sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l)).map (sigmaHitVal a (Sigma.mk a b::l))
        rw [dif_pos rfl]
        change b::List.lookupAll a l=b::(((sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l)).map (sigmaHitVal a (Sigma.mk a b::l)))
        rw [sigmaHitMapShiftCF,ih]
      · rw [sigmaLookupMissCF a (Sigma.mk k b) l (fun h'=>h h'.symm)]
        change List.lookupAll a l=(if e:k=a then sigmaHitZero z a (Sigma.mk k b) l e::(sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk k b) l) else (sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk k b) l)).map (sigmaHitVal a (Sigma.mk k b::l))
        rw [dif_neg h,sigmaHitMapShiftCF,ih]

theorem sigmaLookupConsHitPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : List.lookupAll a (Sigma.mk a b::l)=b::List.lookupAll a l := by
  rw [sigmaLookupsTracePA s z a (Sigma.mk a b::l),sigmaLookupsTracePA s z a l]
  change (if h:a=a then sigmaHitZero z a (Sigma.mk a b) l h::(sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l) else (sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l)).map (sigmaHitVal a (Sigma.mk a b::l))=_
  rw [dif_pos rfl]
  change b::(((sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l)).map (sigmaHitVal a (Sigma.mk a b::l)))=_
  rw [sigmaHitMapShiftCF]

theorem sigmaLookupConsMissPA {α:Type u} {β:α→ Type v} [DecidableEq α] (s:VecShift) (z:VecZero) (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a≠p.1) : List.lookupAll a (p::l)=List.lookupAll a l := by
  rw [sigmaLookupsTracePA s z a (p::l),sigmaLookupsTracePA s z a l]
  change (if e:p.1=a then sigmaHitZero z a p l e::(sigmaHitIndexes s z a l).map (sigmaHitShift s a p l) else (sigmaHitIndexes s z a l).map (sigmaHitShift s a p l)).map (sigmaHitVal a (p::l))=_
  rw [dif_neg (fun e=>h e.symm),sigmaHitMapShiftCF]
end Peanlib.ScopeListSum
