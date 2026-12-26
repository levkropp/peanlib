namespace Peanlib.SeqPairwise
open Stream' Stream'.Seq Peanlib.ScopeListSum Peanlib.SeqPrefix
universe u
theorem consPairPA (c:Cert) {α:Type u} {R:α→α→Prop} {hd:α} {tl:Seq α}
    (hh:∀ x∈tl,R hd x) (ht:tl.Pairwise R) : (Seq.cons hd tl).Pairwise R := by
  intro i j hij x hx y hy
  cases j with
  | zero=>exact False.elim (Nat.not_lt_zero _ hij)
  | succ j=>
    cases i with
    | zero=>
      have e:hd=x:=Option.some.inj hx
      exact e ▸ hh y ⟨j,hy.symm⟩
    | succ i=>exact ht i j ((nLtIff _ _).mp (sUnshift c j i ((nLtIff _ _).mpr hij))) x hx y hy
theorem consElimPA (c:Cert) {α:Type u} {R:α→α→Prop} {hd:α} {tl:Seq α}
    (h:(Seq.cons hd tl).Pairwise R) : (∀ x∈tl,R hd x)∧tl.Pairwise R := by
  constructor
  · intro x hx
    obtain ⟨i,e⟩:=hx
    exact h 0 (i+1) ((nLtIff _ _).mp (sZero c i)) hd rfl x e.symm
  · intro i j hij x hx y hy
    exact h (i+1) (j+1) ((nLtIff _ _).mp (sShift c j i ((nLtIff _ _).mpr hij))) x hx y hy
theorem consNilPA (c:Cert) {α:Type u} {R:α→α→Prop} {hd:α} : (Seq.cons hd Seq.nil).Pairwise R :=
  consPairPA c (fun _ ⟨_,e⟩=>(nomatch e)) (fun _ _ _ _ e=>(nomatch e))
theorem consConsHeadPA (c:Cert) {α:Type u} {R:α→α→Prop} {hd x:α} {tl:Seq α}
    (h:(Seq.cons hd (Seq.cons x tl)).Pairwise R) : R hd x :=
  h 0 1 ((nLtIff _ _).mp (sZero c 0)) hd rfl x rfl
theorem consConsTransPA (c:Cert) {α:Type u} {R:α→α→Prop} [IsTrans α R] {hd x:α} {tl:Seq α}
    (hh:R hd x) (ht:(Seq.cons x tl).Pairwise R) : (Seq.cons hd (Seq.cons x tl)).Pairwise R := by
  apply consPairPA c _ ht
  intro y hy
  obtain ⟨i,e⟩:=hy
  cases i with
  | zero=>exact (Option.some.inj e) ▸ hh
  | succ i=>exact IsTrans.trans _ _ _ hh ((consElimPA c ht).1 y ⟨i,e⟩)
theorem pairTailPA (c:Cert) {α:Type u} {R:α→α→Prop} {s:Seq α} (h:s.Pairwise R) : s.tail.Pairwise R := by
  intro i j hij x hx y hy
  exact h (i+1) (j+1) ((nLtIff _ _).mp (sShift c j i ((nLtIff _ _).mpr hij))) x hx y hy
theorem pairDropPA (c:Cert) {α:Type u} {R:α→α→Prop} {s:Seq α} (h:s.Pairwise R) (n:Nat) : (s.drop n).Pairwise R := by
  induction n with
  | zero=>exact h
  | succ n ih=>exact pairTailPA c ih
theorem allTakePA (c:Cert) {α:Type u} {s:Seq α} {p:α→Prop} (h:∀ x∈s,p x) {n:Nat} {x:α} (hx:x∈s.take n) : p x := by
  obtain ⟨i,e⟩:=basicMemGetPA (sShift c) (sZero c) hx
  have hi:i.val<n:=Nat.lt_of_lt_of_le i.isLt (takeLenPA c n s)
  have he:=rotGetSome (s.take n) i.val i.isLt
  have rd:=takeReadPA c i.val n s
  rw [if_pos hi] at rd
  have ex:some x=s.get? i.val:=(congrArg some e).symm.trans (he.symm.trans rd)
  exact h x ⟨i.val,ex⟩
end Peanlib.SeqPairwise
