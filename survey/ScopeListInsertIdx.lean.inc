namespace Peanlib.ScopeListSum
universe u v
theorem insertIdxEraseSelfPA {α:Type u} (l:List α) (n:Nat) (h:n≠l.length) (a:α) :
    (l.eraseIdx n).insertIdx n a=l.set n a := by
  induction l generalizing n with
  | nil=>cases n with | zero=>exact False.elim (h rfl) | succ n=>rfl
  | cons b l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact congrArg (List.cons b) (ih n (fun e=>h (congrArg Nat.succ e)))
theorem insertIdxEraseGetPA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) (h:n<l.length) :
    (l.eraseIdx n).insertIdx n (l.get ⟨n,h⟩)=l := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact congrArg (List.cons a) (ih n ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))))
theorem eraseIdxInsertSelfCF {α:Type u} (l:List α) (n:Nat) (a:α) : (l.insertIdx n a).eraseIdx n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>cases n with | zero=>rfl | succ n=>exact congrArg (List.cons b) (ih n)
theorem insertIdxSublistCF {α:Type u} (l:List α) (n:Nat) (a:α) : l.Sublist (l.insertIdx n a) := by
  induction l generalizing n with
  | nil=>cases n with | zero=>exact List.Sublist.cons a List.Sublist.slnil | succ n=>exact List.Sublist.slnil
  | cons b l ih=>
    cases n with
    | zero=>exact List.Sublist.cons a (List.Sublist.refl _)
    | succ n=>exact List.Sublist.cons_cons b (ih n)
theorem insertIdxSublistPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (n:Nat) (a:α) : l.Sublist (l.insertIdx n a) :=
  basicEmbedToSubPA shift unshift zero _ _ (basicSubToEmbedPA shift unshift zero (insertIdxSublistCF l n a))
theorem insertIdxSubsetPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (n:Nat) (a:α) : l⊆l.insertIdx n a := by
  intro x hx
  obtain ⟨i,e⟩:=basicMemGetPA shift zero hx
  obtain ⟨emb,_,h⟩:=basicSubToEmbedPA shift unshift zero (insertIdxSublistCF l n a)
  exact ((h i).symm.trans e) ▸ basicGetMemPA unshift _ (emb i)
theorem insertIdxMemCF {α:Type u} (l:List α) (n:Nat) (a b:α) (h:a∈l.insertIdx n b) : a=b ∨ a∈l := by
  induction l generalizing n with
  | nil=>
    cases n with
    | zero=>cases h with | head=>exact Or.inl rfl | tail _ h=>nomatch h
    | succ n=>nomatch h
  | cons c l ih=>
    cases n with
    | zero=>
      cases h with
      | head=>exact Or.inl rfl
      | tail _ h=>exact Or.inr h
    | succ n=>
      cases h with
      | head=>exact Or.inr (List.Mem.head _)
      | tail _ h=>exact (ih n h).elim Or.inl (fun h=>Or.inr (List.Mem.tail _ h))
theorem insertIdxMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (n:Nat) (a b:α) (h:a∈l.insertIdx n b) : a=b ∨ a∈l := by
  induction l generalizing n with
  | nil=>exact insertIdxMemCF [] n a b h
  | cons c l ih=>
    cases n with
    | zero=>exact (basicConsMemPA shift unshift zero a b (c::l)).mp h
    | succ n=>
      cases (basicConsMemPA shift unshift zero a c (l.insertIdx n b)).mp h with
      | inl e=>exact Or.inr (e.symm ▸ List.Mem.head _)
      | inr hm=>exact (ih n hm).elim Or.inl (fun hm=>Or.inr (List.Mem.tail _ hm))
theorem eraseIdxMemCF {α:Type u} (l:List α) (n:Nat) (a:α) (h:a∈l.eraseIdx n) : a∈l := by
  induction l generalizing n with
  | nil=>cases n <;> nomatch h
  | cons b l ih=>
    cases n with
    | zero=>exact List.Mem.tail _ h
    | succ n=>
      cases h with
      | head=>exact List.Mem.head _
      | tail _ h=>exact List.Mem.tail _ (ih n h)
theorem insertIdxPmapProofCF {α:Type u} {p:α→Prop} (l:List α) (n:Nat) (a:α) (hl:∀ x∈l,p x) (ha:p a) :
    ∀ x∈l.insertIdx n a,p x := fun x h=>(insertIdxMemCF l n x a h).elim (fun e=>e.symm ▸ ha) (hl x)
theorem eraseIdxPmapProofCF {α:Type u} {p:α→Prop} (l:List α) (n:Nat) (hl:∀ x∈l,p x) : ∀ x∈l.eraseIdx n,p x :=
  fun x h=>hl x (eraseIdxMemCF l n x h)
theorem insertIdxPmapCF {α:Type u} {β:Type v} {p:α→Prop} (f:∀ a,p a→β) (l:List α) (a:α) (n:Nat) (hl:∀ x∈l,p x) (ha:p a) :
    (l.pmap f hl).insertIdx n (f a ha)=(l.insertIdx n a).pmap f (insertIdxPmapProofCF l n a hl ha) := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact congrArg (List.cons (f b (hl b (List.Mem.head _)))) (ih n (fun x hx=>hl x (List.Mem.tail _ hx)))
theorem eraseIdxPmapCF {α:Type u} {β:Type v} {p:α→Prop} (f:∀ a,p a→β) (l:List α) (hl:∀ x∈l,p x) (n:Nat) :
    (l.pmap f hl).eraseIdx n=(l.eraseIdx n).pmap f (eraseIdxPmapProofCF l n hl) := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact congrArg (List.cons (f b (hl b (List.Mem.head _)))) (ih (fun x hx=>hl x (List.Mem.tail _ hx)) n)
theorem insertIdxMapCF {α:Type u} {β:Type v} (f:α→β) (l:List α) (n:Nat) (a:α) :
    (l.insertIdx n a).map f=(l.map f).insertIdx n (f a) := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>cases n with | zero=>rfl | succ n=>exact congrArg (List.cons (f b)) (ih n)
theorem eraseIdxMapCF {α:Type u} {β:Type v} (f:α→β) (l:List α) (n:Nat) :
    (l.map f).eraseIdx n=(l.eraseIdx n).map f := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>cases n with | zero=>rfl | succ n=>exact congrArg (List.cons (f b)) (ih n)
theorem insertIdxReadBeforePA {α:Type u} (unshift:VecUnshift) (l:List α) (x:α) (n k:Nat) (hn:k<n) (hk:k<l.length) (hk':k<(l.insertIdx n x).length) :
    (l.insertIdx n x).get ⟨k,hk'⟩=l.get ⟨k,hk⟩ := by
  induction l generalizing n k with
  | nil=>exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ hn)
    | succ n=>
      cases k with
      | zero=>rfl
      | succ k=>exact ih n k ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hn))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hk))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hk')))
theorem insertIdxReadSelfPA {α:Type u} (unshift:VecUnshift) (u':BasicLEUnshift) (l:List α) (x:α) (n:Nat) (hn:n≤l.length) (hn':n<(l.insertIdx n x).length) :
    (l.insertIdx n x).get ⟨n,hn'⟩=x := by
  induction l generalizing n with
  | nil=>have e:n=0:=Nat.le_antisymm hn (Nat.zero_le _);subst n;rfl
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact ih n ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr hn))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hn')))
theorem insertIdxReadAfterPA {α:Type u} (unshift:VecUnshift) (l:List α) (x:α) (n k:Nat) (hk:n+k<l.length) (hk':n+k+1<(l.insertIdx n x).length) :
    (l.insertIdx n x).get ⟨n+k+1,hk'⟩=l.get ⟨n+k,hk⟩ := by
  induction l generalizing n k with
  | nil=>exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>
      have e:n+1+k=n+k+1:=Nat.succ_add _ _
      have h1:n+k<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr (e ▸ hk)))
      have hb:n+k+1+1<(l.insertIdx n x).length+1:=Eq.mp (congrArg (fun z=>z<(l.insertIdx n x).length+1) (congrArg Nat.succ e)) hk'
      have h2:n+k+1<(l.insertIdx n x).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hb))
      apply Option.some.inj
      rw [←rotGetSome ((a::l).insertIdx (n+1) x) _ hk',←rotGetSome (a::l) _ hk,e]
      change (l.insertIdx n x).rotGetOpt (n+k+1)=l.rotGetOpt (n+k)
      exact (rotGetSome _ _ h2).trans ((congrArg some (ih n k h1 h2)).trans (rotGetSome _ _ h1).symm)
theorem insertIdxTakePA {α:Type u} (u':BasicLEUnshift) (l:List α) (a:α) (i j:Nat) (h:i≤j) :
    (l.insertIdx j a).take i=l.take i := by
  induction l generalizing i j with
  | nil=>cases j with
    | zero=>have e:i=0:=Nat.le_antisymm h (Nat.zero_le _);subst i;rfl
    | succ j=>rfl
  | cons b l ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      cases j with
      | zero=>nomatch h
      | succ j=>exact congrArg (List.cons b) (ih i j ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h))))
theorem eraseIdxTakePA {α:Type u} (u':BasicLEUnshift) (l:List α) (i j:Nat) (h:i≤j) :
    (l.eraseIdx j).take i=l.take i := by
  induction l generalizing i j with
  | nil=>cases j <;> cases i <;> rfl
  | cons b l ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      cases j with
      | zero=>nomatch h
      | succ j=>exact congrArg (List.cons b) (ih i j ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h))))
end Peanlib.ScopeListSum
