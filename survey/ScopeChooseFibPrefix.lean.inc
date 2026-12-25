namespace Peanlib.ScopeListSum

abbrev FibGraph := Peanlib.Compare.nFib
abbrev ChooseGraph := Peanlib.Compare.nChoose
abbrev CleanFib := Peanlib.Compare.fibNat
abbrev CleanChoose := Peanlib.Compare.chooseNat

abbrev FibTotal := ∀ n,NEx (FibGraph n)
abbrev FacTotal := ∀ n,NEx (Peanlib.Compare.nFac n)
abbrev FibPrefixLaw := ∀ a b L e z : Nat,Cell a b 0 0→Cell a b L e→FibGraph (L+1) z→
  (∀ i x y : Nat,NLt i L→Cell a b i x→FibGraph i y→Cell a b (i+1) (x+y))→e+1=z
abbrev ChoosePrefixLaw := ∀ a b L k e : Nat,Cell a b 0 0→Cell a b L e→
  (∀ i x y : Nat,NLt i L→Cell a b i x→ChooseGraph (i+k) k y→Cell a b (i+1) (x+y))→
  ChooseGraph (L+k) (k+1) e

def prefixSum (f : Nat→Nat) (n : Nat) : Nat := sumNat ((List.range n).map f)

theorem prefixSumStep (f : Nat→Nat) (n : Nat) : prefixSum f (n+1)=prefixSum f n+f n := by
  unfold prefixSum
  rw [cleanRangeRange' (n+1),divisorRangeSnoc,sigmaMapAppend,sigmaSumAppend]
  exact congrArg₂ Nat.add (congrArg (fun l : List Nat=>sumNat (l.map f)) (cleanRangeRange' n).symm)
    ((congrArg (fun t=>f t+0) (Nat.zero_add n)).trans (Nat.add_zero (f n)))

theorem prefixSumFib (app : AppendLaw) (total : FibTotal) (law : FibPrefixLaw) (n : Nat) :
    CleanFib (n+1)=prefixSum CleanFib n+1 := by
  apply Decidable.byContradiction
  intro bad
  let f := prefixSum CleanFib
  apply tableExists app f (n+1)
  intro a no
  apply no
  intro b tf
  have step : ∀ i x y,NLt i n→Cell a b i x→FibGraph i y→Cell a b (i+1) (x+y) := by
    intro i x y hi hx hy
    have il := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ey := (Peanlib.Compare.nFibIff total i y).mp hy
    have e : x+y=f (i+1) := (congrArg₂ Nat.add ex ey).trans (prefixSumStep CleanFib i).symm
    exact Eq.mpr (congrArg (Cell a b (i+1)) e) (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
  exact bad (law a b n _ _ (firstCell tf) (lastCell tf) ((Peanlib.Compare.nFibIff total _ _).mpr rfl) step).symm

theorem prefixSumChoose (app : AppendLaw) (total : FacTotal) (law : ChoosePrefixLaw) (L k : Nat) :
    prefixSum (fun i=>CleanChoose (i+k) k) L=CleanChoose (L+k) (k+1) := by
  apply Decidable.byContradiction
  intro bad
  let g := fun i : Nat=>CleanChoose (i+k) k
  let f := prefixSum g
  apply tableExists app f (L+1)
  intro a no
  apply no
  intro b tf
  have step : ∀ i x y,NLt i L→Cell a b i x→ChooseGraph (i+k) k y→Cell a b (i+1) (x+y) := by
    intro i x y hi hx hy
    have il := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ey := (Peanlib.Compare.nChooseIff total _ _ _).mp hy
    have e : x+y=f (i+1) := (congrArg₂ Nat.add ex ey).trans (prefixSumStep g i).symm
    exact Eq.mpr (congrArg (Cell a b (i+1)) e) (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
  exact bad ((Peanlib.Compare.nChooseIff total _ _ _).mp (law a b L k _ (firstCell tf) (lastCell tf) step))

theorem prefixSumChooseAdd (app : AppendLaw) (total : FacTotal) (law : ChoosePrefixLaw) (n k : Nat) :
    prefixSum (fun i=>CleanChoose (i+k) k) (n+1)=CleanChoose (n+k+1) (k+1) :=
  (prefixSumChoose app total law (n+1) k).trans (congrArg (fun t=>CleanChoose t (k+1)) (Nat.add_right_comm n 1 k))

theorem rangeAddMap (k L : Nat) : (List.range L).map (·+k)=List.range' k L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [cleanRangeRange' (L+1),divisorRangeSnoc,sigmaMapAppend,divisorRangeSnoc]
    exact congrArg₂ List.append ((congrArg (List.map (·+k)) (cleanRangeRange' L).symm).trans ih)
      (congrArg (fun x=>[x]) ((congrArg (·+k) (Nat.zero_add L)).trans (Nat.add_comm L k)))

theorem prefixSubZero {a b : Nat} (h:a≤b) : a-b=0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => exact (Nat.succ_sub_succ a b).trans (ih (Nat.le_of_succ_le_succ h))

theorem prefixSumChooseIcc (app : AppendLaw) (total : FacTotal) (law : ChoosePrefixLaw) (n k : Nat) :
    sumNat ((List.range' k (n+1-k)).map (fun i=>CleanChoose i k))=CleanChoose (n+1) (k+1) := by
  have e := (congrArg (fun t=>sumNat (t.map (fun i=>CleanChoose i k))) (rangeAddMap k (n+1-k)).symm).trans
    (congrArg sumNat (sigmaMapComp (·+k) (fun i=>CleanChoose i k) (List.range (n+1-k))))
  apply e.trans
  by_cases h:k≤n+1
  · obtain ⟨q,eq⟩ := Nat.le.dest h
    have close : n+1-k+k=n+1 := (congrArg (·+k) (readSub eq).symm).trans ((Nat.add_comm q k).trans eq)
    exact (prefixSumChoose app total law _ k).trans (congrArg (fun t=>CleanChoose t (k+1)) close)
  · have lt := Nat.lt_of_not_ge h
    have e0 : n+1-k=0 := prefixSubZero (Nat.le_of_lt lt)
    change prefixSum (fun i=>CleanChoose (i+k) k) (n+1-k)=CleanChoose (n+1) (k+1)
    rw [e0]
    exact (Peanlib.Compare.chooseEmpty (Nat.lt_trans lt (Nat.lt_succ_self _))).symm

end Peanlib.ScopeListSum
