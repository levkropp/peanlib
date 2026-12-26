set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace Peanlib.ScopeListSum
abbrev BellRecType (n:Nat) := (y:Nat)→InvImage (fun x y : Nat=>x<y) (fun x : Nat=>x) y n→Nat

def cleanBellStep : (n:Nat)→BellRecType n→Nat
  | 0,_ => 1
  | n+1,rec => sumNat ((List.range' 0 (n+1)).map (fun i=>Nat.choose n i*rec (n-i) (Nat.lt_succ_of_le (Nat.sub_le _ _))))

def cleanBell := WellFounded.Nat.fix (fun x : Nat=>x) cleanBellStep

theorem bellMapCongr {α β : Type} (f g : α→β) (l : List α) (h:∀ x∈l,f x=g x) : l.map f=l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.map_cons,h a (List.Mem.head _),ih (fun b hb=>h b (List.Mem.tail _ hb))]

theorem bellGoSucc (fuel n : Nat) (h:n+1<fuel+1) : WellFounded.Nat.fix.go (fun x : Nat=>x) cleanBellStep (fuel+1) (n+1) h =
    sumNat ((List.range' 0 (n+1)).map (fun i=>Nat.choose n i*WellFounded.Nat.fix.go (fun x : Nat=>x) cleanBellStep fuel (n-i) (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.sub_le _ _)) (Nat.le_of_lt_succ h)))) := rfl

theorem bellGoCongr (f g n : Nat) (hf:n<f) (hg:n<g) : WellFounded.Nat.fix.go (fun x : Nat=>x) cleanBellStep f n hf=WellFounded.Nat.fix.go (fun x : Nat=>x) cleanBellStep g n hg := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hg)
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [bellGoSucc,bellGoSucc]
        apply congrArg sumNat
        exact bellMapCongr _ _ _ (fun i hi=>congrArg (Nat.choose n i*·) (ih _ _ _ _))

theorem bellFuel (f n : Nat) (h:n<f) : cleanBell n=WellFounded.Nat.fix.go (fun x : Nat=>x) cleanBellStep f n h := by
  unfold cleanBell WellFounded.Nat.fix
  exact bellGoCongr _ _ _ _ _

theorem cleanBellZero : cleanBell 0=1 := (bellFuel 1 0 (Nat.zero_lt_succ _)).trans rfl

theorem cleanBellSucc (n : Nat) : cleanBell (n+1)=sumNat ((List.range' 0 (n+1)).map (fun i=>Nat.choose n i*cleanBell (n-i))) := by
  have e:=bellFuel (n+2) (n+1) (Nat.lt_succ_self _)
  rw [bellGoSucc] at e
  apply e.trans
  apply congrArg sumNat
  exact bellMapCongr _ _ _ (fun i hi=>congrArg (Nat.choose n i*·) (bellFuel (n+1) (n-i) (Nat.lt_succ_of_le (Nat.sub_le _ _))).symm)

abbrev BellChoose := Peanlib.Compare.nChoose
abbrev BellFacTotal := ∀ n,NEx (Peanlib.Compare.nFac n)

theorem bellChooseEq (n k : Nat) : Nat.choose n k=Peanlib.Compare.chooseNat n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change Nat.choose n k+Nat.choose n (k+1)=Peanlib.Compare.chooseNat n k+Peanlib.Compare.chooseNat n (k+1)
      rw [ih k,ih (k+1)]

theorem bellChooseGraph (total:BellFacTotal) (n k : Nat) : BellChoose n k (Nat.choose n k) :=
  (Peanlib.Compare.nChooseIff total n k _).mpr (bellChooseEq n k)

def bellPrefix (n j : Nat) := sumNat ((List.range' 0 j).map (fun i=>Nat.choose n i*cleanBell (n-i)))

theorem bellRangeSnoc (a n : Nat) : List.range' a (n+1)=List.range' a n++[a+n] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a::List.range' (a+1) (n+1)=(a::List.range' (a+1) n)++[a+(n+1)]
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) n++[t]) ((Nat.add_assoc _ _ _).trans (congrArg (a+·) (Nat.add_comm _ _)))))

theorem bellMapAppend {α β : Type} (f : α→β) (l r : List α) : (l++r).map f=l.map f++r.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (f a)) ih

theorem bellSumAppend (l r : List Nat) : sumNat (l++r)=sumNat l+sumNat r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg (a+·) ih).trans (Nat.add_assoc _ _ _).symm

theorem bellPrefixStep (n j : Nat) : bellPrefix n (j+1)=bellPrefix n j+Nat.choose n j*cleanBell (n-j) := by
  unfold bellPrefix
  rw [bellRangeSnoc,Nat.zero_add,bellMapAppend,bellSumAppend]
  exact congrArg (sumNat ((List.range' 0 j).map (fun i=>Nat.choose n i*cleanBell (n-i)))+·) (Nat.add_zero _)

abbrev BellRow (a b n c d : Nat) := ∀ j k x y t,NLe j n→j+k=n→BellChoose n j x→Cell a b k y→Cell c d j t→Cell c d (j+1) (t+x*y)
abbrev BellStep (a b N : Nat) := ∀ n c d z,NLt n N→Cell c d 0 0→BellRow a b n c d→Cell c d (n+1) z→Cell a b (n+1) z
abbrev BellCells (a b N : Nat) := ∀ n,NLe n N→Cell a b n (cleanBell n)
abbrev BellOriginOut := ∀ a b x,Cell a b 0 1→Cell a b 0 x→x=1
abbrev BellStepOut := ∀ a b N n c d z q,BellStep a b N→NLt n N→Cell c d 0 0→BellRow a b n c d→Cell c d (n+1) z→Cell a b (n+1) q→q=z
abbrev BellOneRow := ∀ a b c d z,Cell a b 0 1→Cell c d 0 0→BellRow a b 0 c d→Cell c d 1 z→z=1
abbrev BellTwoRow := ∀ a b c d z,Cell a b 0 1→Cell a b 1 1→Cell c d 0 0→BellRow a b 1 c d→Cell c d 2 z→z=2

theorem bellDiffEq {j k n : Nat} (h : j+k=n) : k=n-j := readSub h

theorem bellRowRead (total : BellFacTotal) (a b N n c d : Nat) (hn:n≤N) (cells:BellCells a b N) (start:Cell c d 0 0) (row:BellRow a b n c d) : ∀ j,j≤n+1→Cell c d j (bellPrefix n j) := by
  intro j; induction j with
  | zero => intro _; exact start
  | succ j ih =>
    intro h
    have hj:=Nat.le_of_succ_le_succ h
    have e : j+(n-j)=n := addSub hj
    have hc := cells (n-j) ((nLeIff _ _).mpr (Nat.le_trans (Nat.sub_le _ _) hn))
    have hp := ih (Nat.le_trans hj (Nat.le_succ _))
    exact Eq.mpr (congrArg (Cell c d (j+1)) (bellPrefixStep n j)) (row j (n-j) _ _ _ ((nLeIff _ _).mpr hj) e (bellChooseGraph total n j) hc hp)

theorem bellTableWitness (app : AppendLaw) (total:BellFacTotal) (N : Nat) (no:∀ a b,Cell a b 0 1→BellStep a b N→BellCells a b N→False) : False := by
  apply tableExists app cleanBell (N+1)
  intro a na
  apply na
  intro b tab
  have cells : BellCells a b N := fun n h=>tab n ((nLtIff _ _).mpr (Nat.lt_succ_of_le ((nLeIff _ _).mp h)))
  have start : Cell a b 0 1 := Eq.mp (congrArg (Cell a b 0) cleanBellZero) (cells 0 ((nLeIff _ _).mpr (Nat.zero_le _)))
  have step : BellStep a b N := by
    intro n c d z hn r0 row tail
    have ni := (nLtIff _ _).mp hn
    have t := bellRowRead total a b N n c d (Nat.le_of_lt ni) cells r0 row (n+1) (Nat.le_refl _)
    have e := cellUnique tail t
    exact Eq.mp (congrArg (Cell a b (n+1)) (cleanBellSucc n |>.trans e.symm)) (cells (n+1) hn)
  exact no a b start step cells

theorem bellRowWitness (app:AppendLaw) (total:BellFacTotal) (a b N n:Nat) (hn:n≤N) (cells:BellCells a b N) (no:∀ c d,Cell c d 0 0→BellRow a b n c d→Cell c d (n+1) (bellPrefix n (n+1))→False) : False := by
  apply tableExists app (bellPrefix n) (n+2)
  intro c nc
  apply nc
  intro d tab
  have r0 := tab 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have rEnd := tab (n+1) ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have row : BellRow a b n c d := by
    intro j k x y t hj e hx hy ht
    have h := (nLeIff _ _).mp hj
    have p := (Peanlib.Compare.nChooseIff total n j _).mp hx
    have ex := p.trans (bellChooseEq n j).symm
    have kEq := bellDiffEq e
    have ky : k≤N := Eq.mpr (congrArg (·≤N) kEq) (Nat.le_trans (Nat.sub_le _ _) hn)
    have ey := cellUnique hy (cells k ((nLeIff _ _).mpr ky))
    have et := cellUnique ht (tab j ((nLtIff _ _).mpr (Nat.lt_trans (Nat.lt_succ_of_le h) (Nat.lt_succ_self _))))
    rw [ex,ey,kEq,et]
    exact Eq.mp (congrArg (Cell c d (j+1)) (bellPrefixStep n j)) (tab (j+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ (Nat.lt_succ_of_le h))))
  exact no c d r0 row rEnd

theorem bellZeroValue (app:AppendLaw) (total:BellFacTotal) (origin:BellOriginOut) : cleanBell 0=1 := by
  apply Decidable.byContradiction; intro bad
  apply bellTableWitness app total 0
  intro a b o step cells
  exact bad (origin a b _ o (cells 0 ((nLeIff _ _).mpr (Nat.le_refl _))))

theorem bellSuccValue (app:AppendLaw) (total:BellFacTotal) (law:BellStepOut) (n:Nat) : cleanBell (n+1)=bellPrefix n (n+1) := by
  apply Decidable.byContradiction; intro bad
  apply bellTableWitness app total (n+1)
  intro a b o step cells
  apply bellRowWitness app total a b (n+1) n (Nat.le_succ _) cells
  intro c d start row tail
  have hn:NLt n (n+1):=(nLtIff _ _).mpr (Nat.lt_succ_self _)
  exact bad (law a b (n+1) n c d _ _ step hn start row tail (cells (n+1) hn))

theorem bellOneValue (app:AppendLaw) (total:BellFacTotal) (law:BellStepOut) (one:BellOneRow) : cleanBell 1=1 := by
  apply Decidable.byContradiction; intro bad
  apply bellTableWitness app total 1
  intro a b o step cells
  apply bellRowWitness app total a b 1 0 (Nat.zero_le _) cells
  intro c d start row tail
  have h:NLt 0 1:=(nLtIff _ _).mpr (Nat.zero_lt_succ _)
  exact bad ((law a b 1 0 c d _ _ step h start row tail (cells 1 h)).trans (one a b c d _ o start row tail))

theorem bellTwoValue (app:AppendLaw) (total:BellFacTotal) (law:BellStepOut) (one:BellOneRow) (two:BellTwoRow) : cleanBell 2=2 := by
  apply Decidable.byContradiction; intro bad
  apply bellTableWitness app total 2
  intro a b o step cells
  apply bellRowWitness app total a b 2 1 (Nat.le_succ _) cells
  intro c d start row tail
  have h:NLt 1 2:=(nLtIff _ _).mpr (Nat.lt_succ_self _)
  have b1 : Cell a b 1 1 := Eq.mp (congrArg (Cell a b 1) (bellOneValue app total law one)) (cells 1 ((nLeIff _ _).mpr (Nat.le_succ _)))
  exact bad ((law a b 2 1 c d _ _ step h start row tail (cells 2 h)).trans (two a b c d _ o b1 start row tail))
theorem bellRangeLoopAppend (k : Nat) (l : List Nat) : List.range.loop k l=List.range' 0 k++l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    change List.range.loop k (k::l)=List.range' 0 (k+1)++l
    have e:=bellRangeSnoc 0 k
    have eq:=e.trans (congrArg (fun t=>List.range' 0 k++[t]) (Nat.zero_add k))
    rw [ih,eq]
    induction (List.range' 0 k) with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons a) ih

theorem bellRangeRange' (k : Nat) : List.range k=List.range' 0 k := by
  exact (bellRangeLoopAppend k []).trans (by induction (List.range' 0 k) with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons a) ih)

theorem bellMapComp {α β γ : Type} (f : α→β) (g : β→γ) (l : List α) : (l.map f).map g=l.map (fun x=>g (f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (g (f a))) ih

theorem bellAntiValue (app:AppendLaw) (total:BellFacTotal) (law:BellStepOut) (n:Nat) : cleanBell (n+1)=sumNat ((List.Nat.antidiagonal n).map (fun ij=>Nat.choose n ij.1*cleanBell ij.2)) := by
  change cleanBell (n+1)=sumNat (((List.range (n+1)).map (fun i=>(i,n-i))).map (fun ij=>Nat.choose n ij.1*cleanBell ij.2))
  rw [bellMapComp,bellRangeRange']
  exact bellSuccValue app total law n
end Peanlib.ScopeListSum
