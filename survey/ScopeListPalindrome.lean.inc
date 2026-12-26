namespace Peanlib.ScopeListSum
universe u v
theorem palReverseAppendCF {α:Type u} (l r:List α) : (l++r).reverse=r.reverse++l.reverse := by
  induction l with
  | nil=>exact (rotAppendNil r.reverse).symm
  | cons a l ih=>
    change (a::(l++r)).reverse=r.reverse++(a::l).reverse
    rw [rotReverseCons,ih,rotReverseCons,rotAppendAssoc]
theorem palAppendCancelPA {α:Type u} (shift:VecShift) (zero:VecZero) (l r t:List α) (h:l++t=r++t) : l=r := by
  have e:l.length=r.length:=by
    have he:=congrArg List.length h
    rw [rotAppendLen,rotAppendLen] at he
    have e':t.length+l.length=t.length+r.length:=(Nat.add_comm _ _).trans (he.trans (Nat.add_comm _ _))
    exact (undo t.length l.length).symm.trans ((congrArg (fun n=>n-t.length) e').trans (undo t.length r.length))
  apply basicExtGetPA shift zero l r e
  intro i hi hj
  apply Option.some.inj
  exact (rotGetSome l i hi).symm.trans ((rotGetAppendLeft l t i hi).symm.trans ((congrArg (fun x:List α=>x.rotGetOpt i) h).trans ((rotGetAppendLeft r t i hj).trans (rotGetSome r i hj))))
theorem palSnocCF {α:Type u} (l:List α) : l=[] ∨ ∃ t a,l=t++[a] := by
  induction l with
  | nil=>exact Or.inl rfl
  | cons a l ih=>
    cases ih with
    | inl e=>subst l;exact Or.inr ⟨[],a,rfl⟩
    | inr h=>obtain ⟨t,b,e⟩:=h;subst l;exact Or.inr ⟨a::t,b,rfl⟩
theorem palReversePA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict)
    (comp:VecComplement) {l:List α} (h:l.Palindrome) : l.reverse=l := by
  induction h with
  | nil=>rfl
  | singleton a=>rfl
  | cons_concat a h ih=>
    rw [basicReverseConsPA shift zero strict,basicReverseConcatPA shift zero strict comp,ih]
    rfl
theorem palOfReverseBoundPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (n:Nat) :
    ∀ l:List α,l.length<n→l.reverse=l→l.Palindrome := by
  induction n with
  | zero=>intro l hn h;exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih=>
    intro l hn e
    cases l with
    | nil=>exact List.Palindrome.nil
    | cons a l=>
      cases palSnocCF l with
      | inl h=>subst l;exact List.Palindrome.singleton a
      | inr h=>
        obtain ⟨t,b,hl⟩:=h
        subst l
        rw [basicReverseConsPA shift zero strict,basicReverseConcatPA shift zero strict comp] at e
        have e':b=a:=(List.cons.inj e).1
        subst b
        have he:t.reverse++[a]=t++[a]:=(List.cons.inj e).2
        have ei:t.reverse=t:=palAppendCancelPA shift zero _ _ _ he
        have hs:(t++[a]).length<n:=(nLtIff _ _).mp (unshift n (t++[a]).length ((nLtIff _ _).mpr hn))
        have hlen:t.length<n:=Nat.lt_of_le_of_lt (by rw [rotAppendLen];exact Nat.le_add_right _ _) hs
        exact List.Palindrome.cons_concat a (ih t hlen ei)
theorem palOfReversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) {l:List α} (h:l.reverse=l) : l.Palindrome :=
    palOfReverseBoundPA shift unshift zero strict comp (l.length+1) l (Nat.lt_succ_self _) h
theorem palAppendReversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (l:List α) :
    (l++l.reverse).Palindrome := by
  apply palOfReversePA shift unshift zero strict comp
  rw [palReverseAppendCF,basicReverseInvPA shift zero comp]
theorem palMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:α→β) {l:List α} (p:l.Palindrome) :
    (l.map f).Palindrome := by
  apply palOfReversePA shift unshift zero strict comp
  exact (basicMapReversePA shift unshift zero comp f l).symm.trans (congrArg (List.map f) (palReversePA shift zero strict comp p))
end Peanlib.ScopeListSum
