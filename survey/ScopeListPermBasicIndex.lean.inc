namespace Peanlib.ScopeListSum
universe u
theorem permSubsetLeftPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r t:List α) (p:l.Perm r) :
    l⊆t↔r⊆t := ⟨fun h _ hm=>h (permMemPA shift unshift zero p.symm _ hm),fun h _ hm=>h (permMemPA shift unshift zero p _ hm)⟩
theorem permSubsetRightPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r t:List α) (p:l.Perm r) :
    t⊆l↔t⊆r := ⟨fun h _ hm=>permMemPA shift unshift zero p _ (h hm),fun h _ hm=>permMemPA shift unshift zero p.symm _ (h hm)⟩
theorem permSetErasePA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) (h:n<l.length) (a:α) :
    (l.set n a).Perm (a::l.eraseIdx n) := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons b l ih=>
    cases n with
    | zero=>exact List.Perm.refl _
    | succ n=>
      have hn:n<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))
      exact ((ih n hn).cons b).trans (List.Perm.swap a b _)
theorem permReadErasePA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) (h:n<l.length) :
    (l.get ⟨n,h⟩::l.eraseIdx n).Perm l := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases n with
    | zero=>exact List.Perm.refl _
    | succ n=>
      have hn:n<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))
      exact (List.Perm.swap a (l.get ⟨n,hn⟩) (l.eraseIdx n)).trans ((ih n hn).cons a)
theorem permInsertBoundPA {α:Type u} (u':BasicLEUnshift) (l:List α) (n:Nat) (h:n≤l.length) (a:α) :
    (l.insertIdx n a).Perm (a::l) := by
  induction l generalizing n with
  | nil=>have e:n=0:=Nat.le_antisymm h (Nat.zero_le _);subst n;exact List.Perm.refl _
  | cons b l ih=>
    cases n with
    | zero=>exact List.Perm.refl _
    | succ n=>
      have hn:n≤l.length:=(nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h))
      exact ((ih n hn).cons b).trans (List.Perm.swap a b _)
theorem permInsertOutsidePA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) (h:l.length<n) (a:α) : l.insertIdx n a=l := by
  induction l generalizing n with
  | nil=>cases n with | zero=>nomatch h | succ n=>rfl
  | cons b l ih=>
    cases n with
    | zero=>nomatch h
    | succ n=>exact congrArg (List.cons b) (ih n ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))))
theorem permInsertIffBoundPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (u':BasicLEUnshift) (l r:List α) (m n:Nat) (hm:m≤l.length) (hn:n≤r.length) (a:α) :
    (l.insertIdx m a).Perm (r.insertIdx n a) ↔ l.Perm r := by
  have pl:=permInsertBoundPA u' l m hm a
  have pr:=permInsertBoundPA u' r n hn a
  constructor
  · intro p;exact permConsInvPA shift unshift zero outside (pl.symm.trans (p.trans pr))
  · intro p;exact pl.trans ((p.cons a).trans pr.symm)
theorem permInsertIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (u':BasicLEUnshift) (l r:List α) (n:Nat) (a:α) :
    (l.insertIdx n a).Perm (r.insertIdx n a) ↔ l.Perm r := by
  by_cases hl:n≤l.length
  · by_cases hr:n≤r.length
    · exact permInsertIffBoundPA shift unshift zero outside u' l r n n hl hr a
    · have er:=permInsertOutsidePA unshift r n (Nat.lt_of_not_ge hr) a
      rw [er]
      constructor
      · intro p
        have h:=permLengthCF ((permInsertBoundPA u' l n hl a).symm.trans p)
        exact False.elim (hr (Nat.le_trans hl (Nat.le.intro (k:=1) h)))
      · intro p;exact False.elim (hr (permLengthCF p ▸ hl))
  · by_cases hr:n≤r.length
    · have el:=permInsertOutsidePA unshift l n (Nat.lt_of_not_ge hl) a
      rw [el]
      constructor
      · intro p
        have h:=permLengthCF (p.trans (permInsertBoundPA u' r n hr a))
        exact False.elim (hl (Nat.le_trans hr (Nat.le.intro (k:=1) h.symm)))
      · intro p;exact False.elim (hl ((permLengthCF p).symm ▸ hr))
    · rw [permInsertOutsidePA unshift l n (Nat.lt_of_not_ge hl) a,permInsertOutsidePA unshift r n (Nat.lt_of_not_ge hr) a]
theorem permGetNonePA {α:Type u} (u':BasicLEUnshift) (l:List α) (n:Nat) (h:l.length≤n) : l.rotGetOpt n=none := by
  induction l generalizing n with
  | nil=>rfl
  | cons a l ih=>
    cases n with
    | zero=>nomatch h
    | succ n=>exact ih n ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h)))
theorem permEraseOutsidePA {α:Type u} (u':BasicLEUnshift) (l:List α) (n:Nat) (h:l.length≤n) : l.eraseIdx n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>nomatch h
    | succ n=>exact congrArg (List.cons a) (ih n ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h))))
theorem permEraseOptIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (u':BasicLEUnshift) (l r:List α) (m n:Nat)
    (e:l.rotGetOpt m=r.rotGetOpt n) : (l.eraseIdx m).Perm (r.eraseIdx n)↔l.Perm r := by
  by_cases hl:m<l.length
  · by_cases hr:n<r.length
    · rw [rotGetSome l m hl,rotGetSome r n hr] at e
      have ea:=Option.some.inj e
      have pl:=permReadErasePA unshift l m hl
      have pr:=permReadErasePA unshift r n hr
      rw [←ea] at pr
      constructor
      · intro p;exact pl.symm.trans ((p.cons _).trans pr)
      · intro p;exact permConsInvPA shift unshift zero outside (pl.trans (p.trans pr.symm))
    · rw [rotGetSome l m hl,permGetNonePA u' r n (Nat.le_of_not_gt hr)] at e;nomatch e
  · by_cases hr:n<r.length
    · rw [permGetNonePA u' l m (Nat.le_of_not_gt hl),rotGetSome r n hr] at e;nomatch e
    · rw [permEraseOutsidePA u' l m (Nat.le_of_not_gt hl),permEraseOutsidePA u' r n (Nat.le_of_not_gt hr)]
theorem permOptionIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r:Option α) :
    l.toList.Perm r.toList ↔ l=r := by
  constructor
  · intro h
    cases l with
    | none=>cases r with | none=>rfl | some b=>nomatch permLengthCF h
    | some a=>
      cases r with
      | none=>nomatch permLengthCF h
      | some b=>
        exact congrArg some ((basicSingletonMemPA shift unshift zero a b).mp (permMemPA shift unshift zero h a (List.Mem.head _)))
  · intro e;subst r;exact List.Perm.refl _
end Peanlib.ScopeListSum
