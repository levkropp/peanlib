namespace Peanlib.ScopeListSum
universe u v
theorem basicEraseConsCF {α:Type u} [BEq α] (a b:α) (l:List α) : (b::l).erase a=bif b==a then l else b::l.erase a := by
  change (match b==a with | true=>l | false=>b::l.erase a)=_
  cases e:b==a <;> rfl
theorem basicBeqMapCF {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f:α→β) (inj:Function.Injective f) (a b:α) : (f a==f b)=(a==b) := by
  cases e:a==b with
  | true=>have he:a=b:=eq_of_beq e;cases he;exact beq_self_eq_true _
  | false=>cases ef:f a==f b with
    | false=>rfl
    | true=>
      have eq:a=b:=inj (eq_of_beq ef)
      cases eq
      exact False.elim (Bool.noConfusion (e.symm.trans (beq_self_eq_true _)))
theorem basicEraseGetEqualCF {α:Type u} (l t:List α) (e:l=t) (i:Nat) (hi:i<l.length) (hj:i<t.length) : l.get ⟨i,hi⟩=t.get ⟨i,hj⟩ := by cases e;rfl
theorem basicMapErasePA {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (inj:Function.Injective f) (a:α) (l:List α) : (l.erase a).map f=(l.map f).erase (f a) := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    rw [basicEraseConsCF]
    change (bif b==a then l else b::l.erase a).map f=(f b::l.map f).erase (f a)
    rw [basicEraseConsCF,basicBeqMapCF f inj]
    cases e:b==a with
    | true=>rfl
    | false=>
      have el:(f b::(l.erase a).map f).length=(f b::(l.map f).erase (f a)).length:=congrArg (fun t=>t.length+1) ih
      apply basicExtGetPA shift zero _ _ el
      intro i hi hj
      cases i with
      | zero=>rfl
      | succ i=>
        have h1:i<((l.erase a).map f).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))
        have h2:i<((l.map f).erase (f a)).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
        exact basicEraseGetEqualCF _ _ ih i h1 h2
theorem basicMapFoldErasePA {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (inj:Function.Injective f) (l t:List α) :
    (t.foldl List.erase l).map f=t.foldl (fun l a=>l.erase (f a)) (l.map f) := by
  have h:∀ i:Nat,i≤t.length→((t.take i).foldl List.erase l).map f=(t.take i).foldl (fun l a=>l.erase (f a)) (l.map f) := by
    intro i
    induction i with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hi
      have hi':i<t.length:=hi
      rw [basicFoldlStepPA unshift List.erase l t i hi',basicFoldlStepPA unshift (fun l a=>l.erase (f a)) (l.map f) t i hi']
      rw [basicMapErasePA shift unshift zero f inj,ih (Nat.le_of_lt hi')]
  have e:=h t.length (Nat.le_refl _)
  rw [basicTakeAllCF] at e
  exact e
theorem basicElemMapCF {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (inj:Function.Injective f) (a:α) (l:List α) : List.elem (f a) (l.map f)=List.elem a l := by
  have h:=basicMapMemInjPA shift unshift zero f inj l a
  cases e:List.elem a l with
  | true=>exact (basicElemIffCF (f a) (l.map f)).mpr (h.mpr ((basicElemIffCF a l).mp e))
  | false=>cases em:List.elem (f a) (l.map f) with
    | false=>rfl
    | true=>exact False.elim (Bool.noConfusion (e.symm.trans ((basicElemIffCF a l).mpr (h.mp ((basicElemIffCF (f a) (l.map f)).mp em)))))
theorem basicMapDiffPA {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (inj:Function.Injective f) (l t:List α) : (l.diff t).map f=(l.map f).diff (t.map f) := by
  induction t generalizing l with
  | nil=>rfl
  | cons a t ih=>
    change (if List.elem a l then (l.erase a).diff t else l.diff t).map f=if List.elem (f a) (l.map f) then ((l.map f).erase (f a)).diff (t.map f) else (l.map f).diff (t.map f)
    rw [basicElemMapCF shift unshift zero f inj]
    by_cases e:List.elem a l
    · rw [if_pos e,if_pos e,ih (l.erase a),basicMapErasePA shift unshift zero f inj]
    · rw [if_neg e,if_neg e,ih l]
theorem basicEraseIdxPermPA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Nat) (h:i<l.length) : l.Perm (l.get ⟨i,h⟩::l.eraseIdx i) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>exact List.Perm.refl _
    | succ i=>
      have hi:i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr h))
      exact (List.Perm.cons a (ih i hi)).trans (List.Perm.swap _ _ _)
theorem basicEraseGetPermPA {α:Type u} [BEq α] [LawfulBEq α] (unshift:VecUnshift) (l:List α) (i:Nat) (h:i<l.length) : (l.erase (l.get ⟨i,h⟩)).Perm (l.eraseIdx i) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>
      change ((a::l).erase a).Perm l
      rw [basicEraseConsCF,beq_self_eq_true]
      exact List.Perm.refl _
    | succ i=>
      have hi:i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr h))
      change ((a::l).erase (l.get ⟨i,hi⟩)).Perm (a::l.eraseIdx i)
      rw [basicEraseConsCF]
      cases e:a==l.get ⟨i,hi⟩ with
      | true=>exact (eq_of_beq e).symm ▸ basicEraseIdxPermPA unshift l i hi
      | false=>exact List.Perm.cons a (ih i hi)
end Peanlib.ScopeListSum
