namespace Peanlib.ScopeListSum
abbrev StirFacGraph := Peanlib.Compare.nFac
abbrev StirChooseGraph := Peanlib.Compare.nChoose
abbrev StirFacTotal := ∀ n,NEx (StirFacGraph n)
abbrev StirFirstRight := ∀ a b N K A B,StirOrigin a b K→StirRowZero a b K→StirColZero a b N K→StirStep a b N K A B→A=1→B=0→∀ i,NLe (i+1) N→NLe 1 K→∀ f q,StirFacGraph i f→StirCell a b K (i+1) 1 q→q=f
abbrev StirSecondRight := ∀ a b N K A B,StirOrigin a b K→StirRowZero a b K→StirColZero a b N K→StirStep a b N K A B→A=0→B=1→∀ i,NLe (i+1) N→NLe 1 K→∀ q,StirCell a b K (i+1) 1 q→q=1
abbrev StirNear := ∀ a b N K A B,StirOrigin a b K→StirRowZero a b K→StirColZero a b N K→StirStep a b N K A B→A+B=1→∀ i,NLe (i+1) N→NLe i K→∀ f q,StirChooseGraph (i+1) 2 f→StirCell a b K (i+1) i q→q=f

theorem stirFacNativeEq (n : Nat) : Nat.factorial n=Peanlib.Compare.facNat n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (n.succ*·) ih

theorem stirChooseNativeEq (n k : Nat) : Nat.choose n k=Peanlib.Compare.chooseNat n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change Nat.choose n k + Nat.choose n (k+1)=Peanlib.Compare.chooseNat n k+Peanlib.Compare.chooseNat n (k+1)
      rw [ih k,ih (k+1)]

theorem stirFirstRightValue (app:AppendLaw) (law:StirFirstRight) (total:StirFacTotal) (n:Nat) : Nat.stirlingFirst (n+1) 1=Nat.factorial n := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app true (n+1) 1
  intro a b o r c step cells
  have hi := (nLeIff (n+1) (n+1)).mpr (Nat.le_refl _)
  have hj := (nLeIff 1 1).mpr (Nat.le_refl _)
  exact bad (law a b (n+1) 1 1 0 o r c step rfl rfl n hi hj _ _ ((Peanlib.Compare.nFactorialIff total n _).mpr (stirFacNativeEq n)) (cells (n+1) 1 hi hj))

theorem stirSecondRightValue (app:AppendLaw) (law:StirSecondRight) (n:Nat) : Nat.stirlingSecond (n+1) 1=1 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app false (n+1) 1
  intro a b o r c step cells
  have hi := (nLeIff (n+1) (n+1)).mpr (Nat.le_refl _)
  have hj := (nLeIff 1 1).mpr (Nat.le_refl _)
  exact bad (law a b (n+1) 1 0 1 o r c step rfl rfl n hi hj _ (cells (n+1) 1 hi hj))

theorem stirNearValue (app:AppendLaw) (law:StirNear) (total:StirFacTotal) (m:Bool) (n:Nat) : StirNative m (n+1) n=Nat.choose (n+1) 2 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m (n+1) n
  intro a b o r c step cells
  have hi := (nLeIff (n+1) (n+1)).mpr (Nat.le_refl _)
  have hj := (nLeIff n n).mpr (Nat.le_refl _)
  have h : StirAlpha m+StirBeta m=1 := by cases m <;> rfl
  exact bad (law a b (n+1) n (StirAlpha m) (StirBeta m) o r c step h n hi hj _ _ ((Peanlib.Compare.nChooseIff total (n+1) 2 _).mpr (stirChooseNativeEq (n+1) 2)) (cells (n+1) n hi hj))
end Peanlib.ScopeListSum
