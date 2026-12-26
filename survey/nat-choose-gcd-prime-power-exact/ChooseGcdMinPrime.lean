import ChooseGcdHost
namespace Peanlib.ScopeListSum

abbrev MinPrimeLaw := ∀ n m : Nat, LeastFactorPA n m → PrimePA m
abbrev MinSearchLaws := NPair MinBaseLaw (NPair MinEvenLaw (NPair MinAdvanceLaw (NPair MinTerminalLaw MinPrimeLaw)))
abbrev MinFacGraph (n m : Nat) := NPair (n=1 → m=1) (n≠1 → LeastFactorPA n m)
abbrev MinFacUnique := ∀ n m k : Nat, MinFacGraph n m → MinFacGraph n k → m=k
abbrev MinFacTotal := ∀ n : Nat, NEx fun m => MinFacGraph n m

theorem leastFromSearch (laws : MinSearchLaws) (n : Nat) (hn : 2≤n) : LeastFactorPA n (cleanMinFac n) := by
  intro no
  apply laws
  intro base next
  apply next
  intro even next
  apply next
  intro advance next
  apply next
  intro terminal _prime
  exact minFacLeastValue base even advance terminal n hn no

theorem minFacZeroClean : cleanMinFac 0=2 := rfl
theorem minFacOneClean : cleanMinFac 1=1 := rfl

theorem minfacZeroLeast (laws : MinSearchLaws) : LeastFactorPA 0 2 := by
  intro no
  apply laws
  intro _base next
  apply next
  intro even _next
  exact even 0 (fun no => no 0 rfl) no

theorem minFacGraphValue (laws : MinSearchLaws) (n : Nat) : MinFacGraph n (cleanMinFac n) := by
  intro no
  apply no
  · intro h; cases h; exact minFacOneClean
  · intro hn
    cases n with
    | zero => exact Eq.mpr (congrArg (LeastFactorPA 0) minFacZeroClean) (minfacZeroLeast laws)
    | succ n =>
      cases n with
      | zero => exact False.elim (hn rfl)
      | succ n => exact leastFromSearch laws _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))

theorem nMinFacIff (laws : MinSearchLaws) (unique : MinFacUnique) (n m : Nat) :
    MinFacGraph n m ↔ cleanMinFac n=m := by
  constructor
  · intro h
    exact unique n (cleanMinFac n) m (minFacGraphValue laws n) h
  · intro h
    exact Eq.mp (congrArg (MinFacGraph n) h) (minFacGraphValue laws n)

end Peanlib.ScopeListSum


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


end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.minFacGraphValue
#print axioms Peanlib.ScopeListSum.genericToFactorPrime
#print axioms Peanlib.ScopeListSum.factorToGenericPrime
