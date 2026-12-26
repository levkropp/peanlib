namespace Peanlib.TapeBlank
open Turing Peanlib.StreamTake Peanlib.StreamTakeFurther Peanlib.ScopeListSum
universe u
theorem repLenPA (c:Cert) {α:Type u} (a:α) (n:Nat) : (List.replicate n a).length=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (List.replicate n a).length+1=n+1
    exact Nat.le_antisymm ((nLeIff _ _).mp (Peanlib.SeqPrefix.sLEShift (pc c) _ _ ((nLeIff _ _).mpr (Nat.le_of_eq ih))))
      ((nLeIff _ _).mp (Peanlib.SeqPrefix.sLEShift (pc c) _ _ ((nLeIff _ _).mpr (Nat.le_of_eq ih.symm))))
theorem repAddPA (c:Cert) {α:Type u} (a:α) (i j:Nat) : List.replicate (i+j) a=List.replicate i a++List.replicate j a := by
  induction i with
  | zero=>rw [Peanlib.FunctionIterate.addComm (ac c) 0 j,Peanlib.FunctionIterate.addZero (ac c) j];rfl
  | succ i ih=>rw [succAddPA c];exact congrArg (List.cons a) ih
theorem appendAssocCF {α:Type u} (x y z:List α) : (x++y)++z=x++(y++z) := by
  induction x with
  | nil=>rfl
  | cons a x ih=>exact congrArg (List.cons a) ih
theorem appendNilCF {α:Type u} (x:List α) : x++[]=x := by
  induction x with
  | nil=>rfl
  | cons a x ih=>exact congrArg (List.cons a) ih
theorem leCancelLeftCF (a i j:Nat) (h:a+i≤a+j) : i≤j := by
  induction a with
  | zero=>rw [Nat.zero_add,Nat.zero_add] at h;exact h
  | succ a ih=>rw [Nat.succ_add,Nat.succ_add] at h;exact ih (Nat.le_of_succ_le_succ h)
theorem eqCancelRightCF (a b c:Nat) (h:a+c=b+c) : a=b := by
  induction c with
  | zero=>exact h
  | succ c ih=>exact ih (Nat.succ.inj h)
theorem leAddRightCF {a b:Nat} (h:a≤b) (c:Nat) : a+c≤b+c := by
  induction c with
  | zero=>exact h
  | succ c ih=>exact Nat.succ_le_succ ih
theorem appendCancelRightPA (c:Cert) {α:Type u} (l r t:List α) (h:l++t=r++t) : l=r := by
  have len:=congrArg List.length h
  rw [lengthAppendPA c,lengthAppendPA c] at len
  have hl:l.length=r.length:=eqCancelRightCF _ _ _ len
  apply basicExtGetPA (Peanlib.SeqPrefix.sShift (pc c)) (Peanlib.SeqPrefix.sZero (pc c)) _ _ hl
  intro i hi hj
  apply Option.some.inj
  exact (rotGetSome l i hi).symm.trans ((rotGetAppendLeft l t i hi).symm.trans ((congrArg (fun a=>a.rotGetOpt i) h).trans ((rotGetAppendLeft r t i hj).trans (rotGetSome r i hj))))
theorem blankRefCF {α:Type u} [Inhabited α] (l:List α) : BlankExtends l l := ⟨0,(appendNilCF l).symm⟩
theorem blankTransPA (c:Cert) {α:Type u} [Inhabited α] {l r t:List α} (h1:BlankExtends l r) (h2:BlankExtends r t) : BlankExtends l t := by
  obtain ⟨i,ei⟩:=h1
  obtain ⟨j,ej⟩:=h2
  subst r
  subst t
  exact ⟨i+j,(appendAssocCF _ _ _).trans (congrArg (fun z=>l++z) (repAddPA c default i j).symm)⟩
theorem blankBelowPA (c:Cert) {α:Type u} [Inhabited α] {l r t:List α} (h1:BlankExtends l r) (h2:BlankExtends l t) (h:r.length≤t.length) : BlankExtends r t := by
  obtain ⟨i,ei⟩:=h1
  obtain ⟨j,ej⟩:=h2
  subst r
  subst t
  rw [lengthAppendPA c,lengthAppendPA c,repLenPA c,repLenPA c] at h
  obtain ⟨k,e⟩:=leAddWitnessCF (leCancelLeftCF _ _ _ h)
  exact ⟨k,(congrArg (fun x=>l++List.replicate x default) e).trans ((congrArg (fun x=>l++x) (repAddPA c default i k)).trans (appendAssocCF _ _ _).symm)⟩
theorem blankAbovePA (c:Cert) {α:Type u} [Inhabited α] {l r t:List α} (h1:BlankExtends r l) (h2:BlankExtends t l) (h:r.length≤t.length) : BlankExtends r t := by
  obtain ⟨i,ei⟩:=h1
  obtain ⟨j,ej⟩:=h2
  have eq:r++List.replicate i default=t++List.replicate j default:=ei.symm.trans ej
  have el:=congrArg List.length eq
  rw [lengthAppendPA c,lengthAppendPA c,repLenPA c,repLenPA c] at el
  have hj:r.length+j≤r.length+i:=el ▸ leAddRightCF h j
  obtain ⟨k,e⟩:=leAddWitnessCF (leCancelLeftCF _ _ _ hj)
  have ei':k+j=i:=(Peanlib.FunctionIterate.addComm (ac c) k j).trans e.symm
  have hEq:(r++List.replicate k default)++List.replicate j default=t++List.replicate j default:=
    (appendAssocCF _ _ _).trans ((congrArg (fun x=>r++x) (repAddPA c default k j).symm).trans ((congrArg (fun z=>r++List.replicate z default) ei').trans eq))
  exact ⟨k,(appendCancelRightPA c _ _ _ hEq).symm⟩
theorem blankRelTransPA (c:Cert) {α:Type u} [Inhabited α] {l r t:List α} (h1:BlankRel l r) (h2:BlankRel r t) : BlankRel l t := by
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact Or.inl (blankTransPA c h1 h2)
  · rcases Nat.le_total l.length t.length with h|h
    · exact Or.inl (blankAbovePA c h1 h2 h)
    · exact Or.inr (blankAbovePA c h2 h1 h)
  · rcases Nat.le_total l.length t.length with h|h
    · exact Or.inl (blankBelowPA c h1 h2 h)
    · exact Or.inr (blankBelowPA c h2 h1 h)
  · exact Or.inr (blankTransPA c h2 h1)
theorem blankEquivPA (c:Cert) (α:Type u) [Inhabited α] : Equivalence (@BlankRel α _) :=
  ⟨fun l=>Or.inl (blankRefCF l),fun h=>h.elim Or.inr Or.inl,fun h1 h2=>blankRelTransPA c h1 h2⟩
end Peanlib.TapeBlank
