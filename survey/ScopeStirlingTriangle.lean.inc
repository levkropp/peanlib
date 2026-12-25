set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace Peanlib.ScopeListSum
abbrev StirNative (m : Bool) (n k : Nat) := if m then Nat.stirlingFirst n k else Nat.stirlingSecond n k
abbrev StirAlpha (m : Bool) : Nat := if m then 1 else 0
abbrev StirBeta (m : Bool) : Nat := if m then 0 else 1
abbrev StirIndex (K i j : Nat) := i*(K+1)+j
abbrev StirCell (a b K i j x : Nat) := Cell a b (StirIndex K i j) x
abbrev StirWeight (A B i j : Nat) := A*i+B*j
abbrev StirOrigin (a b K : Nat) := StirCell a b K 0 0 1
abbrev StirRowZero (a b K : Nat) := ∀ j,NLt 0 j→NLe j K→StirCell a b K 0 j 0
abbrev StirColZero (a b N K : Nat) := ∀ i,NLt i N→StirCell a b K (i+1) 0 0
abbrev StirStep (a b N K A B : Nat) := ∀ i j k x y,NLt i N→NLe j K→j=k+1→StirCell a b K i j x→StirCell a b K i k y→StirCell a b K (i+1) j (StirWeight A B i j*x+y)
abbrev StirOff (a b N K A B : Nat) := ∀ i,NLe i N→∀ j x,NLe j K→NLt i j→StirCell a b K i j x→x=0
abbrev StirDiag (a b N K A B : Nat) := ∀ i,NLe i N→NLe i K→∀ x,StirCell a b K i i x→x=1
abbrev StirOffLaw := ∀ a b N K A B,StirOrigin a b K→StirRowZero a b K→StirColZero a b N K→StirStep a b N K A B→StirOff a b N K A B
abbrev StirDiagLaw := ∀ a b N K A B,StirOrigin a b K→StirRowZero a b K→StirColZero a b N K→StirStep a b N K A B→StirDiag a b N K A B

theorem stirNativeStep (m : Bool) (i j : Nat) : StirNative m (i+1) (j+1)=StirWeight (StirAlpha m) (StirBeta m) i (j+1)*StirNative m i (j+1)+StirNative m i j := by
  cases m
  · change (j+1)*Nat.stirlingSecond i (j+1)+Nat.stirlingSecond i j=(0*i+1*(j+1))*Nat.stirlingSecond i (j+1)+Nat.stirlingSecond i j
    rw [Nat.zero_mul,Nat.one_mul,Nat.zero_add]
  · change i*Nat.stirlingFirst i (j+1)+Nat.stirlingFirst i j=(1*i+0*(j+1))*Nat.stirlingFirst i (j+1)+Nat.stirlingFirst i j
    rw [Nat.zero_mul,Nat.one_mul,Nat.add_zero] <;> rfl

theorem stirNativeOrigin (m : Bool) : StirNative m 0 0=1 := by cases m <;> rfl

theorem stirNativeRowZero (m : Bool) (j : Nat) (h:0<j) : StirNative m 0 j=0 := by
  cases j with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ j => cases m <;> rfl

theorem stirNativeColZero (m : Bool) (i : Nat) : StirNative m (i+1) 0=0 := by cases m <;> rfl

theorem stirIndexRead (K i j : Nat) (hj:j≤K) : StirIndex K i j/(K+1)=i ∧ StirIndex K i j%(K+1)=j := by
  let z := StirIndex K i j
  have e := splitNat (Nat.zero_lt_succ K) z
  have he : (K+1)*(z/(K+1))+z%(K+1)=(K+1)*i+j := e.trans (congrArg (·+j) (Nat.mul_comm i (K+1)))
  exact splitUnique (Nat.mod_lt z (Nat.zero_lt_succ K)) (Nat.lt_succ_of_le hj) he

theorem stirIndexBound (N K i j : Nat) (hi:i≤N) (hj:j≤K) : StirIndex K i j < (N+1)*(K+1) := by
  have le := Nat.mul_le_mul_right (K+1) (Nat.succ_le_succ hi)
  have e : i*(K+1)+(K+1)=(i+1)*(K+1) := by rw [Nat.mul_comm i (K+1),Nat.mul_comm (i+1) (K+1),Nat.mul_succ]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) _) (Eq.mpr (congrArg (·≤(N+1)*(K+1)) e) le)

abbrev StirNativeCells (m : Bool) (a b N K : Nat) := ∀ i j, NLe i N→NLe j K→StirCell a b K i j (StirNative m i j)

theorem stirRectWitness (app : AppendLaw) (m : Bool) (N K : Nat) (no : ∀ a b, StirOrigin a b K→StirRowZero a b K→StirColZero a b N K→StirStep a b N K (StirAlpha m) (StirBeta m)→StirNativeCells m a b N K→False) : False := by
  let f := fun z=>StirNative m (z/(K+1)) (z%(K+1))
  apply tableExists app f ((N+1)*(K+1))
  intro a na
  apply na
  intro b tab
  have cells : StirNativeCells m a b N K := by
    intro i j hi hj
    have h := stirIndexRead K i j ((nLeIff _ _).mp hj)
    have t := tab (StirIndex K i j) ((nLtIff _ _).mpr (stirIndexBound N K i j ((nLeIff _ _).mp hi) ((nLeIff _ _).mp hj)))
    change Cell a b (StirIndex K i j) (StirNative m (StirIndex K i j/(K+1)) (StirIndex K i j%(K+1))) at t
    rw [h.1,h.2] at t; exact t
  have o : StirOrigin a b K := Eq.mp (congrArg (StirCell a b K 0 0) (stirNativeOrigin m)) (cells 0 0 ((nLeIff _ _).mpr (Nat.zero_le N)) ((nLeIff _ _).mpr (Nat.zero_le K)))
  have r : StirRowZero a b K := fun j hj hK=>Eq.mp (congrArg (StirCell a b K 0 j) (stirNativeRowZero m j ((nLtIff _ _).mp hj))) (cells 0 j ((nLeIff _ _).mpr (Nat.zero_le N)) hK)
  have c : StirColZero a b N K := fun i hi=>Eq.mp (congrArg (StirCell a b K (i+1) 0) (stirNativeColZero m i)) (cells (i+1) 0 hi ((nLeIff _ _).mpr (Nat.zero_le K)))
  have step : StirStep a b N K (StirAlpha m) (StirBeta m) := by
    intro i j k x y hi hj e hx hy
    subst j
    have pi := (nLtIff _ _).mp hi
    have pk := (nLeIff _ _).mp hj
    have xi := cellUnique hx (cells i (k+1) ((nLeIff _ _).mpr (Nat.le_of_lt pi)) hj)
    have yi := cellUnique hy (cells i k ((nLeIff _ _).mpr (Nat.le_of_lt pi)) ((nLeIff _ _).mpr (Nat.le_trans (Nat.le_succ _) pk)))
    rw [xi,yi]
    exact Eq.mp (congrArg (StirCell a b K (i+1) (k+1)) (stirNativeStep m i k)) (cells (i+1) (k+1) hi hj)
  exact no a b o r c step cells

theorem stirOffValue (app:AppendLaw) (law:StirOffLaw) (m:Bool) (n k:Nat) (h:n<k) : StirNative m n k=0 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m n k
  intro a b o r c step cells
  exact bad (law a b n k (StirAlpha m) (StirBeta m) o r c step n ((nLeIff _ _).mpr (Nat.le_refl _)) k _ ((nLeIff _ _).mpr (Nat.le_refl _)) ((nLtIff _ _).mpr h) (cells n k ((nLeIff _ _).mpr (Nat.le_refl _)) ((nLeIff _ _).mpr (Nat.le_refl _))))

theorem stirDiagValue (app:AppendLaw) (law:StirDiagLaw) (m:Bool) (n:Nat) : StirNative m n n=1 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m n n
  intro a b o r c step cells
  exact bad (law a b n n (StirAlpha m) (StirBeta m) o r c step n ((nLeIff _ _).mpr (Nat.le_refl _)) ((nLeIff _ _).mpr (Nat.le_refl _)) _ (cells n n ((nLeIff _ _).mpr (Nat.le_refl _)) ((nLeIff _ _).mpr (Nat.le_refl _))))
abbrev StirOriginOut := ∀ a b K x,StirOrigin a b K→StirCell a b K 0 0 x→x=1
abbrev StirRowOut := ∀ a b K j x,StirRowZero a b K→NLt 0 j→NLe j K→StirCell a b K 0 j x→x=0
abbrev StirColOut := ∀ a b N K i x,StirColZero a b N K→NLt i N→StirCell a b K (i+1) 0 x→x=0
abbrev StirStepOut := ∀ a b N K A B i j k x y z,StirStep a b N K A B→NLt i N→NLe j K→j=k+1→StirCell a b K i j x→StirCell a b K i k y→StirCell a b K (i+1) j z→z=StirWeight A B i j*x+y

theorem stirOriginValue (app:AppendLaw) (law:StirOriginOut) (m:Bool) : StirNative m 0 0=1 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m 0 0
  intro a b o r c step cells
  have le0 := (nLeIff 0 0).mpr (Nat.le_refl 0)
  exact bad (law a b 0 _ o (cells 0 0 le0 le0))

theorem stirRowValue (app:AppendLaw) (law:StirRowOut) (m:Bool) (k:Nat) : StirNative m 0 (k+1)=0 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m 0 (k+1)
  intro a b o r c step cells
  have hi := (nLeIff 0 0).mpr (Nat.le_refl 0)
  have hj := (nLeIff (k+1) (k+1)).mpr (Nat.le_refl _)
  exact bad (law a b (k+1) (k+1) _ r ((nLtIff _ _).mpr (Nat.zero_lt_succ _)) hj (cells 0 (k+1) hi hj))

theorem stirColValue (app:AppendLaw) (law:StirColOut) (m:Bool) (n:Nat) : StirNative m (n+1) 0=0 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m (n+1) 0
  intro a b o r c step cells
  have hi := (nLeIff (n+1) (n+1)).mpr (Nat.le_refl _)
  have hj := (nLeIff 0 0).mpr (Nat.le_refl 0)
  exact bad (law a b (n+1) 0 n _ c hi (cells (n+1) 0 hi hj))

theorem stirStepValue (app:AppendLaw) (law:StirStepOut) (m:Bool) (n k:Nat) : StirNative m (n+1) (k+1)=StirWeight (StirAlpha m) (StirBeta m) n (k+1)*StirNative m n (k+1)+StirNative m n k := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m (n+1) (k+1)
  intro a b o r c step cells
  have hi := (nLeIff (n+1) (n+1)).mpr (Nat.le_refl _)
  have hj := (nLeIff (k+1) (k+1)).mpr (Nat.le_refl _)
  have pi := (nLeIff n (n+1)).mpr (Nat.le_succ _)
  have pj := (nLeIff k (k+1)).mpr (Nat.le_succ _)
  exact bad (law a b (n+1) (k+1) (StirAlpha m) (StirBeta m) n (k+1) k _ _ _ step hi hj rfl (cells n (k+1) pi hj) (cells n k pi pj) (cells (n+1) (k+1) hi hj))

theorem stirFirstStepValue (app:AppendLaw) (law:StirStepOut) (n k:Nat) : Nat.stirlingFirst (n+1) (k+1)=n*Nat.stirlingFirst n (k+1)+Nat.stirlingFirst n k := by
  have h:=stirStepValue app law true n k
  change Nat.stirlingFirst (n+1) (k+1)=(1*n+0*(k+1))*Nat.stirlingFirst n (k+1)+Nat.stirlingFirst n k at h
  rw [Nat.one_mul,Nat.zero_mul,Nat.add_zero] at h
  exact h

theorem stirSecondStepValue (app:AppendLaw) (law:StirStepOut) (n k:Nat) : Nat.stirlingSecond (n+1) (k+1)=(k+1)*Nat.stirlingSecond n (k+1)+Nat.stirlingSecond n k := by
  have h:=stirStepValue app law false n k
  change Nat.stirlingSecond (n+1) (k+1)=(0*n+1*(k+1))*Nat.stirlingSecond n (k+1)+Nat.stirlingSecond n k at h
  rw [Nat.zero_mul,Nat.one_mul,Nat.zero_add] at h
  exact h
end Peanlib.ScopeListSum
