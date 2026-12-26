namespace Peanlib.ScopeListSum
abbrev uniformCount (l:List Nat) (k:Nat) := List.countP (fun x=>decide (k=x)) l

def cleanUniformBell (m n : Nat) :=
  let l := List.replicate m n
  let s := l.dedup
  let f := fun k=>k*uniformCount l k
  (Nat.factorial (sumNat (s.map f)) / prodNat (s.map (fun k=>Nat.factorial (f k)))) * prodNat ((s.erase 0).map (fun k=>prodNat ((List.range (uniformCount l k)).map (fun j=>Nat.choose (j*k+k-1) (k-1)))))

def uniformProduct (m n : Nat) := prodNat ((List.range m).map (fun j=>Nat.choose (j*n+n-1) (n-1)))

theorem bellDedupStep (a : Nat) (l : List Nat) : (a::l).dedup=(if ∀ y∈l.dedup,a≠y then a::l.dedup else l.dedup) := rfl

theorem bellDedupReplicate (p k : Nat) (hk:k≠0) : (List.replicate k p).dedup=[p] := by
  induction k with
  | zero => exact False.elim (hk rfl)
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (p::List.replicate (k+1) p).dedup=[p]
      rw [bellDedupStep,ih (fun e=>Nat.noConfusion e)]
      exact if_neg (fun h=>h p (List.Mem.head []) rfl)

theorem uniformCountGo (m n a : Nat) : List.countP.go (fun x=>decide (n=x)) (List.replicate m n) a=m+a := by
  induction m generalizing a with
  | zero => exact (Nat.zero_add _).symm
  | succ m ih =>
    change (bif decide (n=n) then List.countP.go (fun x=>decide (n=x)) (List.replicate m n) (a+1) else List.countP.go (fun x=>decide (n=x)) (List.replicate m n) a)=m+1+a
    rw [show decide (n=n)=true from decide_eq_true rfl,ih]
    exact (congrArg (m+·) (Nat.add_comm a 1)).trans (Nat.add_assoc _ _ _).symm

theorem uniformCountRep (m n : Nat) : uniformCount (List.replicate m n) n=m := (uniformCountGo m n 0).trans (Nat.add_zero _)

theorem uniformFactorialPos (n : Nat) : 0<Nat.factorial n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih

theorem uniformDivSelf (a:Nat) (hp:0<a) : a/a=1 := by
  have e : a*(a/a)+a%a=a*1+0 := (splitNat hp a).trans ((Nat.mul_one a).symm)
  exact (splitUnique (Nat.mod_lt a hp) hp e).1

theorem uniformProdZeroRight (m : Nat) : uniformProduct m 0=1 := by
  unfold uniformProduct
  induction (List.range m) with
  | nil => rfl
  | cons a l ih =>
    change Nat.choose (a*0+0-1) (0-1)*prodNat (l.map (fun j=>Nat.choose (j*0+0-1) (0-1)))=1
    rw [Nat.mul_zero,ih]
    rfl

theorem uniformBellProductEq (m n : Nat) : cleanUniformBell m n=uniformProduct m n := by
  cases m with
  | zero =>
    change Nat.factorial 0/1*1=1
    change 1/1*1=1
    rw [uniformDivSelf 1 (Nat.zero_lt_succ _),Nat.one_mul]
  | succ m =>
    unfold cleanUniformBell
    dsimp only
    rw [bellDedupReplicate n (m+1) (fun e=>Nat.noConfusion e)]
    change Nat.factorial (n*uniformCount (List.replicate (m+1) n) n+0)/(Nat.factorial (n*uniformCount (List.replicate (m+1) n) n)*1)*prodNat (([n].erase 0).map (fun k=>prodNat ((List.range (uniformCount (List.replicate (m+1) n) k)).map (fun j=>Nat.choose (j*k+k-1) (k-1)))))=uniformProduct (m+1) n
    rw [Nat.add_zero,Nat.mul_one,uniformDivSelf _ (uniformFactorialPos _),Nat.one_mul]
    cases n with
    | zero => exact (uniformProdZeroRight _).symm
    | succ n =>
      change prodNat ((List.range (uniformCount (List.replicate (m+1) (n+1)) (n+1))).map (fun j=>Nat.choose (j*(n+1)+(n+1)-1) ((n+1)-1)))*1=uniformProduct (m+1) (n+1)
      rw [uniformCountRep,Nat.mul_one]
      rfl
theorem uniformProdAppend (l r : List Nat) : prodNat (l++r)=prodNat l*prodNat r := by
  induction l with
  | nil => exact (Nat.one_mul _).symm
  | cons a l ih => exact (congrArg (a*·) ih).trans (mulAssoc _ _ _).symm

theorem uniformProductStepNative (m n : Nat) : uniformProduct (m+1) n=uniformProduct m n*Nat.choose (m*n+n-1) (n-1) := by
  unfold uniformProduct
  rw [bellRangeRange',bellRangeRange',bellRangeSnoc,Nat.zero_add,bellMapAppend,uniformProdAppend]
  exact congrArg (prodNat ((List.range' 0 m).map (fun j=>Nat.choose (j*n+n-1) (n-1)))*·) (Nat.mul_one _)

abbrev UniformSub (n k r : Nat) := (((NLe k n → k + r = n) → (NLe n k → r = 0) → False) → False)
abbrev UniformStep (a b m n : Nat) := ∀ i p q x y,NLt i m→UniformSub (i*n+n) 1 p→UniformSub n 1 q→BellChoose p q y→Cell a b i x→Cell a b (i+1) (x*y)
abbrev UniformCells (a b m n : Nat) := ∀ i,NLe i m→Cell a b i (uniformProduct i n)
abbrev UniformZeroLaw := ∀ a b x,Cell a b 0 1→Cell a b 0 x→x=1
abbrev UniformStepLaw := ∀ a b m n i p q x y z,UniformStep a b m n→NLt i m→UniformSub (i*n+n) 1 p→UniformSub n 1 q→BellChoose p q y→Cell a b i x→Cell a b (i+1) z→z=x*y
abbrev UniformSmallLaw := ∀ a b m n,NLe n 1→Cell a b 0 1→UniformStep a b m n→∀ i,NLe i m→∀ x,Cell a b i x→x=1
abbrev UniformOneLaw := ∀ a b n x,Cell a b 0 1→UniformStep a b 1 n→Cell a b 1 x→x=1

theorem uniformTableWitness (app:AppendLaw) (total:BellFacTotal) (m n:Nat) (no:∀ a b,Cell a b 0 1→UniformStep a b m n→UniformCells a b m n→False) : False := by
  apply tableExists app (fun i=>uniformProduct i n) (m+1)
  intro a na
  apply na
  intro b tab
  have cells : UniformCells a b m n := fun i h=>tab i ((nLtIff _ _).mpr (Nat.lt_succ_of_le ((nLeIff _ _).mp h)))
  have base : Cell a b 0 1 := cells 0 ((nLeIff _ _).mpr (Nat.zero_le _))
  have step : UniformStep a b m n := by
    intro i p q x y hi hp hq hy hx
    have h := (nLtIff _ _).mp hi
    have ep := (Peanlib.Compare.nsubIff _ _ _).mp hp
    have eq := (Peanlib.Compare.nsubIff _ _ _).mp hq
    have ey := ((Peanlib.Compare.nChooseIff total p q y).mp hy).trans (bellChooseEq p q).symm
    have ex := cellUnique hx (cells i ((nLeIff _ _).mpr (Nat.le_of_lt h)))
    rw [ex,ey,ep,eq]
    exact Eq.mp (congrArg (Cell a b (i+1)) (uniformProductStepNative i n)) (cells (i+1) hi)
  exact no a b base step cells

theorem uniformZeroValue (app:AppendLaw) (total:BellFacTotal) (law:UniformZeroLaw) (n:Nat) : uniformProduct 0 n=1 := by
  apply Decidable.byContradiction; intro bad
  apply uniformTableWitness app total 0 n
  intro a b o step cells
  exact bad (law a b _ o (cells 0 ((nLeIff _ _).mpr (Nat.le_refl _))))

theorem uniformStepValue (app:AppendLaw) (total:BellFacTotal) (law:UniformStepLaw) (m n:Nat) : uniformProduct (m+1) n=uniformProduct m n*Nat.choose (m*n+n-1) (n-1) := by
  apply Decidable.byContradiction; intro bad
  apply uniformTableWitness app total (m+1) n
  intro a b o step cells
  have hl:NLt m (m+1):=(nLtIff _ _).mpr (Nat.lt_succ_self _)
  exact bad (law a b (m+1) n m _ _ _ _ _ step hl ((Peanlib.Compare.nsubIff _ _ _).mpr rfl) ((Peanlib.Compare.nsubIff _ _ _).mpr rfl) (bellChooseGraph total _ _) (cells m ((nLeIff _ _).mpr (Nat.le_succ _))) (cells (m+1) hl))

theorem uniformSmallValue (app:AppendLaw) (total:BellFacTotal) (law:UniformSmallLaw) (m n:Nat) (h:n≤1) : uniformProduct m n=1 := by
  apply Decidable.byContradiction; intro bad
  apply uniformTableWitness app total m n
  intro a b o step cells
  have hm := (nLeIff m m).mpr (Nat.le_refl _)
  exact bad (law a b m n ((nLeIff _ _).mpr h) o step m hm _ (cells m hm))

theorem uniformOneValue (app:AppendLaw) (total:BellFacTotal) (law:UniformOneLaw) (n:Nat) : uniformProduct 1 n=1 := by
  apply Decidable.byContradiction; intro bad
  apply uniformTableWitness app total 1 n
  intro a b o step cells
  exact bad (law a b n _ o step (cells 1 ((nLeIff _ _).mpr (Nat.le_refl _))))

theorem uniformBellProductEqPA (app:AppendLaw) (total:BellFacTotal) (zero:UniformZeroLaw) (step:UniformStepLaw) (m n:Nat) : cleanUniformBell m n=uniformProduct m n := by
  cases m with
  | zero => exact (uniformBellProductEq 0 n).trans ((uniformZeroValue app total zero n).trans (uniformZeroValue app total zero n).symm)
  | succ m => exact (uniformBellProductEq (m+1) n).trans ((uniformStepValue app total step m n).trans (uniformProductStepNative m n).symm)
end Peanlib.ScopeListSum
