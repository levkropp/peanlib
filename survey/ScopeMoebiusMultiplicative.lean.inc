namespace Peanlib.ScopeListSum

abbrev SignStepLaw := ∀ a y x : Nat,Peanlib.Compare.nRem (a+1) 2 y→Peanlib.Compare.nRem a 2 x→y+x=1

theorem signPowStep (law : SignStepLaw) (a : Nat) : Int.pow (-1) (a+1) = -(Int.pow (-1) a) := by
  have e := law a _ _ ((Peanlib.Compare.nmodIff _ _ _).mpr rfl) ((Peanlib.Compare.nmodIff _ _ _).mpr rfl)
  rw [moebiusSignPow,moebiusSignPow]
  by_cases h : a%2=0
  · rw [h,Nat.add_zero] at e
    rw [if_pos h,if_neg (fun z=>Nat.noConfusion (z.symm.trans e))]
  · have r : a%2=1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt a (Nat.succ_pos 1))) (Nat.pos_of_ne_zero h)
    rw [r] at e
    have z : (a+1)%2=0 := Nat.succ.inj e
    rw [if_neg h,if_pos z]
    rfl

theorem signPowAdd (law : SignStepLaw) (a b : Nat) : Int.pow (-1) (a+b)=Int.pow (-1) a*Int.pow (-1) b := by
  induction b with
  | zero =>
    change Int.pow (-1) a=Int.pow (-1) a*1
    cases moebiusSignEqOr a with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl
  | succ b ih =>
    change Int.pow (-1) (a+b+1)=Int.pow (-1) a*Int.pow (-1) (b+1)
    rw [signPowStep law (a+b), signPowStep law b,ih]
    cases moebiusSignEqOr a with
    | inl h =>
      cases moebiusSignEqOr b with
      | inl k => rw [h,k]; rfl
      | inr k => rw [h,k]; rfl
    | inr h =>
      cases moebiusSignEqOr b with
      | inl k => rw [h,k]; rfl
      | inr k => rw [h,k]; rfl

theorem moebiusMultValue (laws : SqLaws) (sqProduct : SqProductLaw)
    (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (step : SignStepLaw)
    (m n : Nat) (cop : Nat.Coprime m n) : cleanMoebius (m*n)=cleanMoebius m*cleanMoebius n := by
  let : Decidable (cleanSquarefree m) := cleanSquarefreeDec m
  let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
  by_cases hm : cleanSquarefree m
  · by_cases hn : cleanSquarefree n
    · have hmn := (sqProductValue laws sqProduct m n).mpr ⟨cop,hm,hn⟩
      have card := factorCardMul app product base evenLaw advance terminal leastPrime occurs cancel m n (cleanSquarefreeNonzero hm) (cleanSquarefreeNonzero hn)
      rw [moebiusOfSquarefree laws (m*n) hmn,moebiusOfSquarefree laws m hm,moebiusOfSquarefree laws n hn,card]
      exact signPowAdd step _ _
    · have hmn : ¬cleanSquarefree (m*n) := fun h=>hn ((sqProductValue laws sqProduct m n).mp h).2.2
      rw [moebiusZeroOfNot laws (m*n) hmn,moebiusZeroOfNot laws n hn]
      exact (Int.mul_zero _).symm
  · have hmn : ¬cleanSquarefree (m*n) := fun h=>hm ((sqProductValue laws sqProduct m n).mp h).2.1
    rw [moebiusZeroOfNot laws (m*n) hmn,moebiusZeroOfNot laws m hm]
    cases moebiusEqOr laws n with
    | inl e => rw [e]; rfl
    | inr h => cases h with
      | inl e => rw [e]; rfl
      | inr e => rw [e]; rfl
end Peanlib.ScopeListSum
