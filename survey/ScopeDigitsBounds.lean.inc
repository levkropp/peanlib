namespace Peanlib.ScopeListSum

theorem indexOfMem {l : List Nat} {x : Nat} (h : x∈l) : ∃ i, i<l.length ∧ readNat l i=x := by
  induction h with
  | head l => exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail a h ih =>
    obtain ⟨i,hi,e⟩ := ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

abbrev DigitResidues (a c l b : Nat) :=
    ∀ j x, NLt j l → Cell a c j x → NEx fun q => RGraphPA q b x

abbrev DigitBoundLaw := ∀ a c l b i x : Nat, NLt 0 b → NLt i l → Cell a c i x →
    DigitResidues a c l b → NLt x b

theorem digitBoundValue (app : AppendLaw) (claim : DigitBoundLaw) {b n x : Nat}
    (hb : 1<b) (hx : x∈cleanDigits b n) : x<b := by
  apply Decidable.byContradiction
  intro bad
  obtain ⟨i,hi,ex⟩ := indexOfMem hx
  let l := cleanDigits b n
  let f := readNat l
  apply tableExists app f l.length
  intro a no
  apply no
  intro c tf
  have bounded : DigitResidues a c l.length b := by
    intro j z hj hz reject
    have hj' := (nLtIff _ _).mp hj
    have e := cellUnique hz (tf j hj)
    cases e
    apply reject (quotientScan b n j)
    exact Eq.mpr (congrArg (RGraphPA (quotientScan b n j) b) (quotientDigit b n hb j hj')) (remGraphPA _ _)
  have cell : Cell a c i x := Eq.mp (congrArg (Cell a c i) ex) (tf i ((nLtIff _ _).mpr hi))
  exact bad ((nLtIff _ _).mp (claim a c l.length b i x ((nLtIff _ _).mpr (Nat.lt_trans (Nat.zero_lt_succ _) hb)) ((nLtIff _ _).mpr hi) cell bounded))

end Peanlib.ScopeListSum
