namespace Peanlib.ScopeListSum
universe u v
def cleanGetD {α:Type u} (l:List α) (n:Nat) (d:α) : α := (l.rotGetOpt n).getD d
def cleanGetI {α:Type u} [Inhabited α] (l:List α) (n:Nat) : α := cleanGetD l n default
theorem getDReadOptPA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) (h:n<l.length) :
    l.rotGetOpt n=some (l.get ⟨n,h⟩) := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact ih n ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem getDReadPA {α:Type u} (unshift:VecUnshift) (l:List α) (d:α) (n:Nat) (h:n<l.length) :
    cleanGetD l n d=l.get ⟨n,h⟩ := congrArg (fun o=>o.getD d) (getDReadOptPA unshift l n h)
theorem getDSomeCF {α:Type u} (l:List α) (i:Fin l.length) : (l.rotGetOpt i.val).isSome := by rw [rotGetSome l i.val i.isLt];rfl
theorem getDReadSomePA {α:Type u} (unshift:VecUnshift) (l:List α) (d:α) (i:Fin l.length) :
    cleanGetD l i.val d=(l.rotGetOpt i.val).get (getDSomeCF l i) := by
  have aux:∀ (o:Option α) (a:α),o=some a→∀ h:o.isSome,o.getD d=o.get h := by
    intro o a e h
    cases o with | none=>nomatch e | some b=>rfl
  exact aux _ _ (getDReadOptPA unshift l i.val i.isLt) _
theorem getDNonePA {α:Type u} (u':BasicLEUnshift) (l:List α) (n:Nat) (h:l.length≤n) : l.rotGetOpt n=none := by
  induction l generalizing n with
  | nil=>rfl
  | cons a l ih=>
    cases n with
    | zero=>nomatch h
    | succ n=>exact ih n ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h)))
theorem getDDefaultPA {α:Type u} (u':BasicLEUnshift) (l:List α) (d:α) (n:Nat) (h:l.length≤n) : cleanGetD l n d=d :=
  congrArg (fun o=>o.getD d) (getDNonePA u' l n h)
theorem getDMapPA {α:Type u} {β:Type v} (unshift:VecUnshift) (u':BasicLEUnshift) (l:List α) (d:α) (n:Nat) (f:α→β) :
    cleanGetD (l.map f) n (f d)=f (cleanGetD l n d) := by
  by_cases h:n<l.length
  · have hm:n<(l.map f).length:=(basicMapLengthCF f l).symm ▸ h
    rw [getDReadPA unshift _ _ _ hm,getDReadPA unshift _ _ _ h]
    exact (basicMapReadPA unshift f l n h hm).symm
  · have hn:l.length≤n:=Nat.le_of_not_gt h
    rw [getDDefaultPA u' _ _ _ ((basicMapLengthCF f l).symm ▸ hn),getDDefaultPA u' _ _ _ hn]
theorem getDRepLengthCF {α:Type u} (n:Nat) (a:α) : (List.replicate n a).length=n := by
  induction n with | zero=>rfl | succ n ih=>exact congrArg Nat.succ ih
theorem getDRepReadPA {α:Type u} (unshift:VecUnshift) (a d:α) (i n:Nat) (h:i<n) :
    cleanGetD (List.replicate n a) i d=a := by
  induction n generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem getDRepDefaultPA {α:Type u} (unshift:VecUnshift) (u':BasicLEUnshift) (a:α) (r n:Nat) :
    ((List.replicate r a).rotGetOpt n).getD a=a := by
  by_cases h:n<r
  · exact getDRepReadPA unshift a a n r h
  · exact getDDefaultPA u' _ _ _ ((getDRepLengthCF r a).symm ▸ Nat.le_of_not_gt h)
theorem getDAppendLeftPA {α:Type u} (unshift:VecUnshift) (l r:List α) (d:α) (n:Nat) (h:n<l.length) :
    cleanGetD (l++r) n d=cleanGetD l n d := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact ih n ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem getDAppendRightPA {α:Type u} (u':BasicLEUnshift) (l r:List α) (d:α) (n:Nat) (h:l.length≤n) :
    cleanGetD (l++r) n d=cleanGetD r (n-l.length) d := by
  induction l generalizing n with
  | nil=>rfl
  | cons a l ih=>
    cases n with
    | zero=>nomatch h
    | succ n=>
      rw [show n+1-(a::l).length=n-l.length from Nat.succ_sub_succ_eq_sub _ _]
      exact ih n ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h)))
theorem getDSurjPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (u':BasicLEUnshift) (l:List α) (d:α) :
    Function.Surjective (fun n=>cleanGetD l n d) ↔ ∀ x,x=d ∨ x∈l := by
  constructor
  · intro h x
    obtain ⟨i,e⟩:=h x
    by_cases hl:i<l.length
    · exact Or.inr ((e.symm.trans (getDReadPA unshift l d i hl)) ▸ basicGetMemPA unshift l ⟨i,hl⟩)
    · exact Or.inl (e.symm.trans (getDDefaultPA u' l d i (Nat.le_of_not_gt hl)))
  · intro h x
    cases h x with
    | inl e=>exact ⟨l.length,(getDDefaultPA u' l d l.length (Nat.le_refl _)).trans e.symm⟩
    | inr hm=>
      obtain ⟨i,e⟩:=basicMemGetPA shift zero hm
      exact ⟨i.val,(getDReadPA unshift l d i.val i.isLt).trans e⟩
theorem getDReversePA {α:Type u} (unshift:VecUnshift) (comp:VecComplement) (l:List α) (i:Nat) (h:i<l.length) :
    cleanGetD l.reverse i=cleanGetD l (l.length-1-i) := by
  have hr:i<l.reverse.length:=(rotRevLen l).symm ▸ h
  have hi:i≤l.length-1:=Nat.le_sub_one_of_lt h
  have he:i+(l.length-1-i)=l.length-1:=addSub hi
  have en:l.length-1+1=l.length:=(Nat.add_comm _ _).trans (addSub (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) h)))
  have el:i+(l.length-1-i)+1=l.length:=(congrArg Nat.succ he).trans en
  have hj:l.length-1-i<l.length:=(nLtIff _ _).mp (comp _ _ _ el)
  have er:=basicRevReadPA comp l ⟨i,hr⟩ hj
  exact congrArg (fun o=>fun d=>o.getD d) ((getDReadOptPA unshift l.reverse i hr).trans ((congrArg some er).trans (getDReadOptPA unshift l (l.length-1-i) hj).symm))
end Peanlib.ScopeListSum
