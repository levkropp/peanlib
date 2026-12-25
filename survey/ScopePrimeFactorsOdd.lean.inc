namespace Peanlib.ScopeListSum

abbrev OddFactorCandidate (n p : Nat) := factorPrime p ∧ p∣n ∧ p%2=1
abbrev CleanOddFactor (n : Nat) := ∃ p : Nat, factorPrime p ∧ p∣n ∧ ∃ k : Nat,p=2*k+1
abbrev OddGraphFactor (p : Nat) := NEx (fun k=>p=2*k+1)
abbrev OddPrimeLaw := ∀ p : Nat, PrimePA p → (p=2→False) → OddGraphFactor p
abbrev FourOrOddLaw := ∀ n : Nat, NLt 2 n → (DvdGraphPA 4 n→False) →
    NEx (fun p=>NPair (PrimePA p) (NPair (DvdGraphPA p n) (OddGraphFactor p)))

def oddFactorDecision (n p : Nat) : Decidable (OddFactorCandidate n p) :=
  letI : Decidable (factorPrime p) := Peanlib.FactorizationView.primeDecision p
  letI : Decidable (p∣n) := cleanDvdDec p n
  inferInstance

def boundedFactorEx (P : Nat → Prop) (d : ∀ p,Decidable (P p)) : (n : Nat) → Decidable (∃ p : Nat,p<n ∧ P p)
  | 0 => isFalse (fun ⟨p,h,_⟩=>Nat.not_lt_zero p h)
  | k+1 =>
    match d k,boundedFactorEx P d k with
    | isTrue h,_ => isTrue ⟨k,Nat.lt_succ_self _,h⟩
    | _,isTrue h => isTrue (by obtain ⟨p,lt,hp⟩ := h; exact ⟨p,Nat.lt_trans lt (Nat.lt_succ_self _),hp⟩)
    | isFalse no,isFalse prev => isFalse (by
        rintro ⟨p,lt,hp⟩
        by_cases e:p=k
        · exact no (Eq.mp (congrArg P e) hp)
        · exact prev ⟨p,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) e,hp⟩)

theorem oddGraphMod (p : Nat) (h : OddGraphFactor p) : p%2=1 := by
  apply Decidable.byContradiction
  intro no
  apply h
  intro k e
  exact no (splitUnique (Nat.mod_lt p (show 0<2 from Nat.zero_lt_succ _)) (show 1<2 from Nat.lt_succ_self _)
    ((splitNat (show 0<2 from Nat.zero_lt_succ _) p).trans e)).2

theorem modOddWitness (p : Nat) (h : p%2=1) : ∃ k : Nat,p=2*k+1 :=
  ⟨p/2, (splitNat (show 0<2 from Nat.zero_lt_succ _) p).symm.trans (congrArg (2*(p/2)+·) h)⟩

theorem oddCandidateWitness (n : Nat) (h : ∃ p : Nat,p<n+1 ∧ OddFactorCandidate n p) : CleanOddFactor n := by
  obtain ⟨p,_,hp,hd,odd⟩ := h
  exact ⟨p,hp,hd,modOddWitness p odd⟩

theorem oddPrimeUniqueIfNoCandidate (n : Nat) (hn : n≠0) (law : OddPrimeLaw)
    (h : ¬ ∃ p : Nat,p<n+1 ∧ OddFactorCandidate n p) : ∀ {d : Nat},factorPrime d → d∣n → d=2 := by
  intro d hp hd
  apply Decidable.byContradiction
  intro ne
  have odd := oddGraphMod d (law d (primePAFromValue d hp) ne)
  exact h ⟨d,Nat.lt_succ_of_le (Peanlib.Compare.dvdSmaller hd hn),hp,hd,odd⟩

theorem oddCandidateFromFourPA (n : Nat) (hn : 2<n) (h4 : ¬4∣n) (law : FourOrOddLaw) :
    ∃ p : Nat,p<n+1 ∧ OddFactorCandidate n p := by
  let : Decidable (∃ p : Nat,p<n+1 ∧ OddFactorCandidate n p) :=
    boundedFactorEx (OddFactorCandidate n) (oddFactorDecision n) (n+1)
  apply Decidable.byContradiction
  intro bad
  apply law n ((nLtIff _ _).mpr hn) (fun hd=>h4 ((Peanlib.Compare.nDvdIff 4 n).mp hd))
  intro p claim
  apply claim
  intro hp rest
  apply rest
  intro hd odd
  have dn := (Peanlib.Compare.nDvdIff p n).mp hd
  exact bad ⟨p,Nat.lt_succ_of_le (Peanlib.Compare.dvdSmaller dn (Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) hn))),
    primePAValue p hp,dn,oddGraphMod p odd⟩

end Peanlib.ScopeListSum

