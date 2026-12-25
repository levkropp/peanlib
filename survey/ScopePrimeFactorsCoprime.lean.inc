namespace Peanlib.ScopeListSum

abbrev CoprimeGraphFactor (a b : Nat) := ∀ d, DvdGraphPA d a → DvdGraphPA d b → d=1
abbrev FactorCoprimeLaw := ∀ a b d : Nat, CoprimeGraphFactor a b → DvdGraphPA d a → DvdGraphPA d b → d=1

theorem factorCommonOne (law : FactorCoprimeLaw) (a b d : Nat) (h : Nat.Coprime a b) (ha : d∣a) (hb : d∣b) : d=1 :=
  law a b d ((Peanlib.Compare.nCoprimeIff a b).mpr h) (dvdGraphPA ha) (dvdGraphPA hb)

theorem factorPermCoprimeValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (law : FactorCoprimeLaw)
    (a b : Nat) (h : Nat.Coprime a b) : (cleanPrimeFactorsList (a*b)).Perm (cleanPrimeFactorsList a++cleanPrimeFactorsList b) := by
  by_cases ha : a=0
  · subst a
    have e : b=1 := factorCommonOne law 0 b b h ⟨0,(Nat.mul_zero _).symm⟩ ⟨1,(Nat.mul_one _).symm⟩
    subst b
    have left : cleanPrimeFactorsList (0*1)=[] := cleanFactorsZero
    have right : cleanPrimeFactorsList 0++cleanPrimeFactorsList 1=[] := congrArg₂ List.append cleanFactorsZero cleanFactorsOne
    exact Eq.mpr (congrArg₂ List.Perm left right) List.Perm.nil
  · by_cases hb : b=0
    · subst b
      have e : a=1 := factorCommonOne law a 0 a h ⟨1,(Nat.mul_one _).symm⟩ ⟨0,(Nat.mul_zero _).symm⟩
      subst a
      have left : cleanPrimeFactorsList (1*0)=[] := cleanFactorsZero
      have right : cleanPrimeFactorsList 1++cleanPrimeFactorsList 0=[] := congrArg₂ List.append cleanFactorsOne cleanFactorsZero
      exact Eq.mpr (congrArg₂ List.Perm left right) List.Perm.nil
    · exact factorPermMulValue app product base evenLaw advance terminal leastPrime occurs cancel a b ha hb

theorem factorDisjointValue (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (leastPrime : DvdLeastPrimeLaw) (law : FactorCoprimeLaw) (a b : Nat) (h : Nat.Coprime a b) :
    List.Disjoint (cleanPrimeFactorsList a) (cleanPrimeFactorsList b) := by
  intro p ha hb
  have pp := factorPrimeAtMember base evenLaw advance terminal leastPrime ha
  have e := factorCommonOne law a b p h (factorMemberDvdValue app product member ha) (factorMemberDvdValue app product member hb)
  exact pp.not_isUnit ((factorUnitOne p).mpr e)

theorem factorContainsTrue (p : Nat) (l : List Nat) : l.contains p=true ↔ p∈l := by
  induction l with
  | nil => exact ⟨fun e=>Bool.noConfusion e,fun h=>nomatch h⟩
  | cons a l ih =>
    change ((match p==a with | true=>true | false=>l.contains p)=true) ↔ p∈a::l
    by_cases e : p=a
    · rw [show (p==a)=true from decide_eq_true e]
      subst p
      exact ⟨fun _=>List.Mem.head _,fun _=>rfl⟩
    · rw [show (p==a)=false from decide_eq_false e]
      constructor
      · intro h; exact List.Mem.tail a (ih.mp h)
      · intro h
        cases h with
        | head => exact False.elim (e rfl)
        | tail _ h => exact ih.mpr h

theorem factorInsertMem (p a : Nat) (l : List Nat) : p∈l.insert a ↔ p=a ∨ p∈l := by
  unfold List.insert
  by_cases hl : l.contains a=true
  · rw [if_pos hl]
    constructor
    · intro h; exact Or.inr h
    · intro h
      cases h with
      | inl e => exact Eq.mpr (congrArg (fun x=>x∈l) e) ((factorContainsTrue a l).mp hl)
      | inr hm => exact hm
  · rw [if_neg hl]
    constructor
    · intro h
      cases h with
      | head => exact Or.inl rfl
      | tail _ hm => exact Or.inr hm
    · intro h
      cases h with
      | inl e => exact Eq.mpr (congrArg (fun x=>x∈a::l) e) (List.Mem.head _)
      | inr hm => exact List.Mem.tail a hm

theorem factorUnionMem (p : Nat) (l r : List Nat) : p∈List.union l r ↔ p∈l ∨ p∈r := by
  induction l with
  | nil =>
    exact ⟨fun h=>Or.inr h,fun h=>h.elim (fun hm=>nomatch hm) id⟩
  | cons a l ih =>
    change (p∈(List.union l r).insert a) ↔ p∈a::l ∨ p∈r
    constructor
    · intro h
      cases (factorInsertMem p a (List.union l r)).mp h with
      | inl e => exact Or.inl (Eq.mpr (congrArg (fun x=>x∈a::l) e) (List.Mem.head _))
      | inr h =>
        cases ih.mp h with
        | inl hm => exact Or.inl (List.Mem.tail a hm)
        | inr hm => exact Or.inr hm
    · intro h
      apply (factorInsertMem p a (List.union l r)).mpr
      cases h with
      | inl hm =>
        cases hm with
        | head => exact Or.inl rfl
        | tail _ hm => exact Or.inr (ih.mpr (Or.inl hm))
      | inr hm => exact Or.inr (ih.mpr (Or.inr hm))

end Peanlib.ScopeListSum

