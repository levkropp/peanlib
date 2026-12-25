namespace Peanlib.ScopeListSum

abbrev RowStep (n a b L : Nat) := ∀ i x y : Nat,NLt i L→Cell a b i x→ChooseGraph n i y→Cell a b (i+1) (x+y)
abbrev RowSumGraph (n L e : Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 0)
  (NPair (RowStep n a b L) (Cell a b L e))
abbrev RowSumLaw := ∀ n e : Nat,RowSumGraph n (n+1) e→PowerGraphPA 2 n e
abbrev RowPascalLaw := ∀ n L a b c d x y z : Nat,Cell a b 0 0→Cell c d 0 0→
  RowStep n a b (L+1)→RowStep (n+1) c d (L+1)→Cell a b L x→Cell a b (L+1) y→Cell c d (L+1) z→z=x+y
abbrev RowTotalLaw := ∀ n L : Nat,NEx (RowSumGraph n L)

theorem rowGraphValue (app : AppendLaw) (total : FacTotal) (n L : Nat) :
    RowSumGraph n L (prefixSum (CleanChoose n) L) := by
  intro reject
  let g := CleanChoose n
  let f := prefixSum g
  apply tableExists app f (L+1)
  intro a ha
  apply ha
  intro b tf
  have step : RowStep n a b L := by
    intro i x y hi hx hy
    have il := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ey := (Peanlib.Compare.nChooseIff total n i y).mp hy
    have e : x+y=f (i+1) := (congrArg₂ Nat.add ex ey).trans (prefixSumStep g i).symm
    exact Eq.mpr (congrArg (Cell a b (i+1)) e) (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
  exact reject a (fun r=>r b (fun no=>no (firstCell tf) (fun no'=>no' step (lastCell tf))))

theorem rowSumValue (app : AppendLaw) (total : FacTotal) (law : RowSumLaw) (n : Nat) :
    prefixSum (CleanChoose n) (n+1)=Nat.pow 2 n :=
  powerGraphValue 2 n _ (law n _ (rowGraphValue app total n (n+1)))

abbrev ChooseRaiseLaw := ∀ n k x y : Nat,ChooseGraph n k x→ChooseGraph (n+1) (k+1) y→(n+1)*x=y*(k+1)

theorem chooseRaiseValue (total : FacTotal) (law : ChooseRaiseLaw) (n k : Nat) :
    (k+1)*CleanChoose (n+1) (k+1)=(n+1)*CleanChoose n k :=
  (Nat.mul_comm _ _).trans (law n k _ _ ((Peanlib.Compare.nChooseIff total _ _ _).mpr rfl)
    ((Peanlib.Compare.nChooseIff total _ _ _).mpr rfl)).symm

theorem prefixSumShift (f : Nat→Nat) (n : Nat) :
    prefixSum f (n+1)=f 0+prefixSum (fun i=>f (i+1)) n := by
  induction n with
  | zero => rw [prefixSumStep]; exact Nat.add_comm _ _
  | succ n ih =>
    rw [prefixSumStep f (n+1),prefixSumStep (fun i=>f (i+1)) n,ih]
    exact Nat.add_assoc _ _ _

theorem prefixSumScale (a : Nat) (f : Nat→Nat) (n : Nat) :
    prefixSum (fun i=>a*f i) n=a*prefixSum f n := by
  induction n with
  | zero => exact (Nat.mul_zero a).symm
  | succ n ih => rw [prefixSumStep,prefixSumStep,ih,Nat.mul_add]

theorem rowWeightedSum (app : AppendLaw) (total : FacTotal) (row : RowSumLaw)
    (raise : ChooseRaiseLaw) (n : Nat) :
    prefixSum (fun i=>i*CleanChoose n i) (n+1)=n*Nat.pow 2 (n-1) := by
  cases n with
  | zero => rfl
  | succ n =>
    have shift := prefixSumShift (fun i=>i*CleanChoose (n+1) i) (n+1)
    change prefixSum (fun i=>i*CleanChoose (n+1) i) (n+2)=0*CleanChoose (n+1) 0+
      prefixSum (fun i=>(i+1)*CleanChoose (n+1) (i+1)) (n+1) at shift
    rw [Nat.zero_mul,Nat.zero_add] at shift
    exact shift.trans ((prefixSumCongr _ _ (chooseRaiseValue total raise n) (n+1)).trans
      ((prefixSumScale (n+1) (CleanChoose n) (n+1)).trans (congrArg ((n+1)*·) (rowSumValue app total row n))))

abbrev CentralChooseLaw := ∀ n i x y : Nat,ChooseGraph (2*n) i x→ChooseGraph (2*n) n y→NLe x y

theorem prefixSumAdd (f : Nat→Nat) (a b : Nat) :
    prefixSum f (a+b)=prefixSum f a+prefixSum (fun i=>f (a+i)) b := by
  induction b with
  | zero => exact (Nat.add_zero _).symm
  | succ b ih =>
    rw [Nat.add_succ,prefixSumStep f (a+b),prefixSumStep (fun i=>f (a+i)) b,ih]
    exact Nat.add_assoc _ _ _

theorem prefixSumCongrOn (f g : Nat→Nat) (n : Nat) (h : ∀ i,i<n→f i=g i) :
    prefixSum f n=prefixSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSumStep,prefixSumStep]
    exact congrArg₂ Nat.add (ih (fun i hi=>h i (Nat.lt_trans hi (Nat.lt_succ_self _)))) (h n (Nat.lt_succ_self _))

theorem prefixSumMirror (f : Nat→Nat) (n : Nat) :
    prefixSum (fun i=>f (n-i)) (n+1)=prefixSum f (n+1) := by
  induction n with
  | zero =>
    rw [prefixSumStep,prefixSumStep]
    rfl
  | succ n ih =>
    have e := prefixSumShift (fun i=>f (n+1-i)) (n+1)
    have g : ∀ i : Nat, f (n+1-(i+1))=f (n-i) := fun i=>congrArg f (Nat.succ_sub_succ n i)
    exact e.trans ((congrArg (f (n+1)+·) (prefixSumCongr _ _ g (n+1))).trans
      ((congrArg (f (n+1)+·) ih).trans ((Nat.add_comm _ _).trans (prefixSumStep f (n+1)).symm)))

theorem rowPowerFour (app : AppendLaw) (powLaw : DivPowerMulLaw) (n : Nat) :
    Nat.pow 2 (2*n)=Nat.pow 4 n :=
  (powerGraphValue 2 (2*n) _ (powLaw 2 2 4 (powGraphPA app 2 2) n _ (powGraphPA app 4 n))).symm

theorem rowReflectValue (total : FacTotal) (symm : ChooseSymmLaw) (r a b : Nat) (e : a+b=r) :
    CleanChoose r a=CleanChoose r b :=
  Eq.mp (congrArg (fun t=>CleanChoose t a=CleanChoose t b) e) (cleanChooseSymm total symm a b)

theorem rowHalfSum (app : AppendLaw) (total : FacTotal) (row : RowSumLaw)
    (symm : ChooseSymmLaw) (powLaw : DivPowerMulLaw) (m : Nat) :
    prefixSum (CleanChoose (2*m+1)) (m+1)=Nat.pow 4 m := by
  let f := CleanChoose (2*m+1)
  have reflEq : ∀ i,i<m+1→f ((m+1)+i)=f (m-i) := by
    intro i hi
    have e : (m+1+i)+(m-i)=2*m+1 :=
      ((Nat.add_assoc (m+1) i (m-i)).trans (congrArg ((m+1)+·) (addSub (Nat.le_of_lt_succ hi)))).trans
        ((Nat.add_right_comm m 1 m).trans (congrArg (·+1) (twoMulValue m).symm))
    exact rowReflectValue total symm (2*m+1) ((m+1)+i) (m-i) e
  have mirror := (prefixSumCongrOn _ _ (m+1) reflEq).trans (prefixSumMirror f m)
  have len : (m+1)+(m+1)=(2*m+1)+1 := by
    rw [Nat.add_succ,Nat.add_right_comm m 1 m,(twoMulValue m).symm]
  have sumEq := (prefixSumAdd f (m+1) (m+1)).trans (congrArg (prefixSum f (m+1)+·) mirror)
  have rowEq := (congrArg (prefixSum f) len).trans (rowSumValue app total row (2*m+1))
  have whole := sumEq.symm.trans rowEq
  have rightPow : Nat.pow 2 (2*m+1)=2*Nat.pow 4 m :=
    (congrArg (·*2) (rowPowerFour app powLaw m)).trans (Nat.mul_comm _ 2)
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) ((twoMulValue _).trans (whole.trans rightPow))

theorem prefixSumBound (f : Nat→Nat) (B : Nat) (h : ∀i,f i≤B) (n : Nat) :
    prefixSum f n≤n*B := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [prefixSumStep,Nat.succ_mul]
    exact Nat.add_le_add ih (h n)

theorem rowCentralBound (app : AppendLaw) (total : FacTotal) (row : RowSumLaw)
    (powLaw : DivPowerMulLaw) (central : CentralChooseLaw) (n : Nat) :
    Nat.pow 4 n≤(2*n+1)*Peanlib.Compare.centralNat n := by
  have bound : ∀ i,CleanChoose (2*n) i≤CleanChoose (2*n) n := fun i=>
    (nLeIff _ _).mp (central n i _ _ ((Peanlib.Compare.nChooseIff total _ _ _).mpr rfl)
      ((Peanlib.Compare.nChooseIff total _ _ _).mpr rfl))
  have h := prefixSumBound (CleanChoose (2*n)) (CleanChoose (2*n) n) bound (2*n+1)
  exact Eq.mp (congrArg (fun t=>t≤(2*n+1)*CleanChoose (2*n) n)
    ((rowSumValue app total row (2*n)).trans (rowPowerFour app powLaw n))) h

end Peanlib.ScopeListSum
