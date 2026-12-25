namespace Peanlib.ScopeListSum

abbrev CleanGenericPrime (p : Nat) := p≠0 ∧ ¬ factorUnit p ∧ ∀ a b : Nat, p∣a*b → p∣a ∨ p∣b
abbrev CleanPrimePow (n : Nat) := ∃ p k : Nat, CleanGenericPrime p ∧ 0<k ∧ Nat.pow p k=n

abbrev PrimeMulChoice (p a b : Nat) := (DvdGraphPA p a→False)→DvdGraphPA p b
abbrev PrimeMulPALaw := ∀ p a b : Nat, PrimePA p →
  NPair (DvdGraphPA p (a*b)→PrimeMulChoice p a b) (PrimeMulChoice p a b→DvdGraphPA p (a*b))

theorem factorToGenericPrime (law : PrimeMulPALaw) (p : Nat) (h : factorPrime p) : CleanGenericPrime p := by
  refine ⟨Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower p h)),h.not_isUnit,?_⟩
  intro a b hd
  let : Decidable (p∣a) := cleanDvdDec p a
  by_cases ha:p∣a
  · exact Or.inl ha
  · apply Or.inr
    let : Decidable (p∣b) := cleanDvdDec p b
    apply Decidable.byContradiction
    intro bad
    apply law p a b (primePAFromValue p h)
    intro f reverse
    exact bad ((Peanlib.Compare.nDvdIff p b).mp (f (dvdGraphPA hd) (fun r=>ha ((Peanlib.Compare.nDvdIff p a).mp r))))

theorem genericToFactorPrime (p : Nat) (h : CleanGenericPrime p) : factorPrime p := by
  refine ⟨h.2.1,?_⟩
  intro a b e
  have hp : 0<p := Nat.zero_lt_of_ne_zero h.1
  have dvd : p∣a*b := ⟨1,e.symm.trans (Nat.mul_one p).symm⟩
  cases h.2.2 a b dvd with
  | inl da =>
    obtain ⟨q,ea⟩ := da
    have eq : p*(q*b)=p := (mulAssoc p q b).symm.trans ((congrArg (·*b) ea.symm).trans e.symm)
    have qb : q*b=1 := Nat.eq_of_mul_eq_mul_left hp (eq.trans (Nat.mul_one p).symm)
    exact Or.inr ⟨⟨b,q,(Nat.mul_comm b q).trans qb,qb⟩,rfl⟩
  | inr db =>
    obtain ⟨q,eb⟩ := db
    have eq : p*(q*a)=p := (mulAssoc p q a).symm.trans ((congrArg (·*a) eb.symm).trans ((Nat.mul_comm b a).trans e.symm))
    have qa : q*a=1 := Nat.eq_of_mul_eq_mul_left hp (eq.trans (Nat.mul_one p).symm)
    exact Or.inl ⟨⟨a,q,(Nat.mul_comm a q).trans qa,qa⟩,rfl⟩

theorem factorDedupSingleton (l : List Nat) (h : l.dedup.length=1) : ∃ p : Nat,l.dedup=[p] := by
  cases e : l.dedup with
  | nil => exact False.elim (Nat.noConfusion ((congrArg List.length e).symm.trans h))
  | cons a l =>
    cases l with
    | nil => exact ⟨a,rfl⟩
    | cons b l =>
      have no := (congrArg List.length e).symm.trans h
      exact False.elim (Nat.noConfusion (Nat.succ.inj no))

theorem factorMembersSingleton {l : List Nat} {p : Nat} (e : l.dedup=[p]) :
    ∀ x∈l,x=p := by
  intro x h
  have hm := Eq.mp (congrArg (fun r=>x∈r) e) ((factorDedupMem x l).mpr h)
  cases hm with
  | head => rfl
  | tail _ h => cases h

end Peanlib.ScopeListSum

