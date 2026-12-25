namespace Peanlib.ScopeListSum

abbrev CleanMulti := Peanlib.Compare.multiNat
abbrev ChooseSymmLaw := ∀ a b x y : Nat,ChooseGraph (a+b) a x→ChooseGraph (a+b) b y→x=y

theorem prefixSumCongr (f g : Nat→Nat) (h : ∀ i,f i=g i) (n : Nat) :
    prefixSum f n=prefixSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSumStep,prefixSumStep,ih,h n]

theorem cleanChooseSymm (total : FacTotal) (law : ChooseSymmLaw) (a b : Nat) :
    CleanChoose (a+b) a=CleanChoose (a+b) b :=
  law a b _ _ ((Peanlib.Compare.nChooseIff total _ _ _).mpr rfl)
    ((Peanlib.Compare.nChooseIff total _ _ _).mpr rfl)

theorem prefixSumMultiZero (n : Nat) : prefixSum (CleanMulti 0) (n+1)=1 := by
  induction n with
  | zero =>
    rw [prefixSumStep]
    change 0 + Peanlib.Compare.multiNat 0 0=1
    exact (Nat.zero_add _).trans (Peanlib.Compare.multiZero 0)
  | succ n ih =>
    rw [prefixSumStep,ih]
    change 1 + Peanlib.Compare.multiNat 0 (n+1)=1
    rw [Peanlib.Compare.multiEmpty,Nat.add_zero]

theorem prefixMultiToChoose (total : FacTotal) (symm : ChooseSymmLaw) (k i : Nat) :
    CleanMulti (k+1) i=CleanChoose (i+k) k := by
  have row : (k+1)+i-1=i+k :=
    (congrArg (·-1) (Nat.succ_add k i)).trans (Nat.add_comm k i)
  exact (Peanlib.Compare.multiValue (k+1) i).trans
    ((congrArg (fun t=>CleanChoose t i) row).trans (cleanChooseSymm total symm i k))

theorem prefixSumMulti (app : AppendLaw) (total : FacTotal) (hockey : ChoosePrefixLaw)
    (symm : ChooseSymmLaw) (n k : Nat) :
    prefixSum (CleanMulti k) (n+1)=CleanChoose (n+k) k := by
  cases k with
  | zero =>
    apply (prefixSumMultiZero n).trans
    change 1=Peanlib.Compare.chooseNat (n+0) 0
    rw [Peanlib.Compare.chooseNat]
  | succ k =>
    exact (prefixSumCongr (CleanMulti (k+1)) (fun i=>CleanChoose (i+k) k) (prefixMultiToChoose total symm k) (n+1)).trans
      (prefixSumChooseAdd app total hockey n k)

end Peanlib.ScopeListSum
