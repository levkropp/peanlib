
namespace Peanlib.ScopeListSum
universe u
theorem rangeAdjPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) (l:List α) :
    l.IsChain r↔∀ (i:Nat) (h:i+1<l.length),r (l.get ⟨i,Nat.lt_of_le_of_lt (Nat.le_succ i) h⟩) (l.get ⟨i+1,h⟩) := by
  constructor
  · intro h
    induction h with
    | nil=>intro i hi;exact False.elim (Nat.not_lt_zero _ hi)
    | singleton a=>
      intro i hi
      exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp (unshift 0 i ((nLtIff _ _).mpr hi))))
    | @cons_cons a b l hab htail ih=>
      intro i hi
      cases i with
      | zero=>exact hab
      | succ i=>
        have h:i+1<(b::l).length:=(nLtIff _ _).mp (unshift (b::l).length (i+1) ((nLtIff _ _).mpr hi))
        exact ih i h
  · intro h
    induction l with
    | nil=>exact List.IsChain.nil
    | cons a l ih=>
      cases l with
      | nil=>exact List.IsChain.singleton a
      | cons b l=>
        have h0:1<(a::b::l).length:=(nLtIff _ _).mp (shift (b::l).length 0 (zero l.length))
        apply List.IsChain.cons_cons (h 0 h0)
        apply ih
        intro i hi
        exact h (i+1) ((nLtIff _ _).mp (shift (b::l).length (i+1) ((nLtIff _ _).mpr hi)))

theorem findSomePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Bool) (l:List α) (x:α) (h:l.find? p=some x) :
    x∈l ∧ p x=true := by
  induction l with
  | nil=>cases h
  | cons a l ih=>
    change (bif p a then some a else l.find? p)=some x at h
    cases e:p a
    · rw [e] at h
      have ih:=ih h
      exact ⟨(basicConsMemPA shift unshift zero x a l).mpr (Or.inr ih.1),ih.2⟩
    · rw [e] at h
      have eq: a=x:=Option.some.inj h
      subst x
      exact ⟨(basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl),e⟩
theorem findNonePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Bool) (l:List α) (h:l.find? p=none) (x:α) (hx:x∈l) (hp:p x=true) : False := by
  induction l with
  | nil=>nomatch hx
  | cons a l ih=>
    change (bif p a then some a else l.find? p)=none at h
    cases e:p a
    · rw [e] at h
      cases (basicConsMemPA shift unshift zero x a l).mp hx with
      | inl eq=>exact Bool.noConfusion (e.symm.trans (eq ▸ hp))
      | inr hm=>exact ih h hm
    · rw [e] at h
      cases h
theorem findPermPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Bool) (l r:List α)
    (h:l.Perm r) (uniq:∀ x y:α,x∈l→p x=true→y∈l→p y=true→x=y) : l.find? p=r.find? p := by
  cases el:l.find? p with
  | none=>
    cases er:r.find? p with
    | none=>rfl
    | some y=>
      have hy:=findSomePA shift unshift zero p r y er
      exact False.elim (findNonePA shift unshift zero p l el y (permMemPA shift unshift zero h.symm y hy.1) hy.2)
  | some x=>
    cases er:r.find? p with
    | none=>
      have hx:=findSomePA shift unshift zero p l x el
      exact False.elim (findNonePA shift unshift zero p r er x (permMemPA shift unshift zero h x hx.1) hx.2)
    | some y=>
      have hx:=findSomePA shift unshift zero p l x el
      have hy:=findSomePA shift unshift zero p r y er
      exact congrArg some (uniq x y hx.1 hx.2 (permMemPA shift unshift zero h.symm y hy.1) hy.2)
theorem findCongrPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p q:α→Bool) (l:List α)
    (h:∀ x∈l,p x=q x) : l.find? p=l.find? q := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have e:=h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))
    change (bif p a then some a else l.find? p)=(bif q a then some a else l.find? q)
    rw [e]
    cases eq:q a
    · exact ih (fun x hx=>h x ((basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx)))
    · rfl
theorem chainOfFnPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) (r:α→α→Prop) :
    (List.ofFn f).IsChain r↔∀ (i:Nat) (hi:i+1<n),r (f ⟨i,Nat.lt_of_le_of_lt (Nat.le_succ i) hi⟩) (f ⟨i+1,hi⟩) := by
  have len:=ofFnLenCF n f
  constructor
  · intro h i hi
    have h1:i+1<(List.ofFn f).length:=len.symm ▸ hi
    have e:=(rangeAdjPA shift unshift zero r (List.ofFn f)).mp h i h1
    rw [ofFnGetPA unshift n f i _ (Nat.lt_of_le_of_lt (Nat.le_succ i) hi),ofFnGetPA unshift n f (i+1) _ hi] at e
    exact e
  · intro h
    apply (rangeAdjPA shift unshift zero r (List.ofFn f)).mpr
    intro i hi
    have h1:i+1<n:=len ▸ hi
    rw [ofFnGetPA unshift n f i _ (Nat.lt_of_le_of_lt (Nat.le_succ i) h1),ofFnGetPA unshift n f (i+1) _ h1]
    exact h i h1
end Peanlib.ScopeListSum
