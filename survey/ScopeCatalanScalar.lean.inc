namespace Peanlib.ScopeListSum
abbrev CatRec (n:Nat) := (y:Nat)→InvImage (fun x y : Nat=>x<y) (fun x : Nat=>x) y n→Nat

def cleanCatStep : (n : Nat)→CatRec n→Nat
 | 0,_=>1
 | n+1,rec=>sumNat ((List.finRange (n+1)).map (fun i=>rec i.val i.isLt*rec (n-i.val) (Nat.lt_succ_of_le (Nat.sub_le _ _))))

def cleanCat := WellFounded.Nat.fix (fun x:Nat=>x) cleanCatStep

theorem catGoSucc (fuel n : Nat) (h:n+1<fuel+1) : WellFounded.Nat.fix.go (fun x : Nat=>x) cleanCatStep (fuel+1) (n+1) h =
    sumNat ((List.finRange (n+1)).map (fun i=>WellFounded.Nat.fix.go (fun x : Nat=>x) cleanCatStep fuel i.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ h))*WellFounded.Nat.fix.go (fun x : Nat=>x) cleanCatStep fuel (n-i.val) (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.sub_le _ _)) (Nat.le_of_lt_succ h)))) := rfl

theorem catGoCongr (f g n : Nat) (hf:n<f) (hg:n<g) : WellFounded.Nat.fix.go (fun x : Nat=>x) cleanCatStep f n hf=WellFounded.Nat.fix.go (fun x : Nat=>x) cleanCatStep g n hg := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hg)
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [catGoSucc,catGoSucc]
        apply congrArg sumNat
        apply bellMapCongr
        intro i hi
        rw [ih g i.val _ _,ih g (n-i.val) _ _]

theorem catFuel (f n : Nat) (h:n<f) : cleanCat n=WellFounded.Nat.fix.go (fun x : Nat=>x) cleanCatStep f n h := by
  unfold cleanCat WellFounded.Nat.fix
  exact catGoCongr _ _ _ _ _

theorem cleanCatZero : cleanCat 0=1 := (catFuel 1 0 (Nat.zero_lt_succ _)).trans rfl

theorem cleanCatSucc (n : Nat) : cleanCat (n+1)=sumNat ((List.finRange (n+1)).map (fun i=>cleanCat i.val*cleanCat (n-i.val))) := by
  have e:=catFuel (n+2) (n+1) (Nat.lt_succ_self _)
  rw [catGoSucc] at e
  apply e.trans
  apply congrArg sumNat
  apply bellMapCongr
  intro i hi
  rw [← catFuel (n+1) i.val i.isLt,← catFuel (n+1) (n-i.val) (Nat.lt_succ_of_le (Nat.sub_le _ _))]

theorem catFinLoopMapVal (n k : Nat) (h:k≤n) (acc:List (Fin n)) : (Fin.foldr.loop n (fun x l=>x::l) k h acc).map Fin.val=List.range.loop k (acc.map Fin.val) := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    change (Fin.foldr.loop n (fun x l=>x::l) k _ (⟨k,h⟩::acc)).map Fin.val=List.range.loop k (k::acc.map Fin.val)
    exact ih (Nat.le_of_lt h) (⟨k,h⟩::acc)

theorem catFinRangeMapVal (n:Nat) : (List.finRange n).map Fin.val=List.range n := catFinLoopMapVal n n (Nat.le_refl _) []

def catPrefix (n j:Nat) := sumNat ((List.range' 0 j).map (fun i=>cleanCat i*cleanCat (n-i)))

theorem catRangeEq (n:Nat) : sumNat ((List.finRange (n+1)).map (fun i=>cleanCat i.val*cleanCat (n-i.val)))=catPrefix n (n+1) := by
  unfold catPrefix
  rw [← bellRangeRange']
  rw [← catFinRangeMapVal]
  exact congrArg sumNat (bellMapComp Fin.val (fun i=>cleanCat i*cleanCat (n-i)) _).symm

theorem catPrefixStep (n j:Nat) : catPrefix n (j+1)=catPrefix n j+cleanCat j*cleanCat (n-j) := by
  unfold catPrefix
  rw [bellRangeSnoc,Nat.zero_add,bellMapAppend,bellSumAppend]
  exact congrArg (sumNat ((List.range' 0 j).map (fun i=>cleanCat i*cleanCat (n-i)))+·) (Nat.add_zero _)

abbrev CatRow (a b n c d:Nat) := ∀ j k x y t,NLe j n→j+k=n→Cell a b j x→Cell a b k y→Cell c d j t→Cell c d (j+1) (t+x*y)
abbrev CatStep (a b N:Nat) := ∀ n c d z,NLt n N→Cell c d 0 0→CatRow a b n c d→Cell c d (n+1) z→Cell a b (n+1) z
abbrev CatCells (a b N:Nat) := ∀ n,NLe n N→Cell a b n (cleanCat n)
abbrev CatOriginOut := ∀ a b x,Cell a b 0 1→Cell a b 0 x→x=1
abbrev CatStepOut := ∀ a b N n c d z q,CatStep a b N→NLt n N→Cell c d 0 0→CatRow a b n c d→Cell c d (n+1) z→Cell a b (n+1) q→q=z
abbrev CatOneRow := ∀ a b c d z,Cell a b 0 1→Cell c d 0 0→CatRow a b 0 c d→Cell c d 1 z→z=1
abbrev CatTwoRow := ∀ a b c d z,Cell a b 0 1→Cell a b 1 1→Cell c d 0 0→CatRow a b 1 c d→Cell c d 2 z→z=2
abbrev CatThreeRow := ∀ a b c d z,Cell a b 0 1→Cell a b 1 1→Cell a b 2 2→Cell c d 0 0→CatRow a b 2 c d→Cell c d 3 z→z=5

theorem catRowRead (a b N n c d:Nat) (hn:n≤N) (cells:CatCells a b N) (start:Cell c d 0 0) (row:CatRow a b n c d) : ∀ j,j≤n+1→Cell c d j (catPrefix n j) := by
  intro j; induction j with
  | zero => intro _; exact start
  | succ j ih =>
    intro h
    have hj:=Nat.le_of_succ_le_succ h
    have e : j+(n-j)=n := addSub hj
    have hc := cells (n-j) ((nLeIff _ _).mpr (Nat.le_trans (Nat.sub_le _ _) hn))
    have cj := cells j ((nLeIff _ _).mpr (Nat.le_trans hj hn))
    have hp := ih (Nat.le_trans hj (Nat.le_succ _))
    exact Eq.mpr (congrArg (Cell c d (j+1)) (catPrefixStep n j)) (row j (n-j) _ _ _ ((nLeIff _ _).mpr hj) e cj hc hp)

theorem catTableWitness (app:AppendLaw) (N:Nat) (no:∀ a b,Cell a b 0 1→CatStep a b N→CatCells a b N→False) : False := by
  apply tableExists app cleanCat (N+1)
  intro a na
  apply na
  intro b tab
  have cells : CatCells a b N := fun n h=>tab n ((nLtIff _ _).mpr (Nat.lt_succ_of_le ((nLeIff _ _).mp h)))
  have start : Cell a b 0 1 := Eq.mp (congrArg (Cell a b 0) cleanCatZero) (cells 0 ((nLeIff _ _).mpr (Nat.zero_le _)))
  have step : CatStep a b N := by
    intro n c d z hn r0 row tail
    have ni := (nLtIff _ _).mp hn
    have t := catRowRead a b N n c d (Nat.le_of_lt ni) cells r0 row (n+1) (Nat.le_refl _)
    have e := cellUnique tail t
    exact Eq.mp (congrArg (Cell a b (n+1)) (cleanCatSucc n |>.trans ((catRangeEq n).trans e.symm))) (cells (n+1) hn)
  exact no a b start step cells

theorem catRowWitness (app:AppendLaw) (a b N n:Nat) (hn:n≤N) (cells:CatCells a b N) (no:∀ c d,Cell c d 0 0→CatRow a b n c d→Cell c d (n+1) (catPrefix n (n+1))→False) : False := by
  apply tableExists app (catPrefix n) (n+2)
  intro c nc
  apply nc
  intro d tab
  have r0 := tab 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have rEnd := tab (n+1) ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have row : CatRow a b n c d := by
    intro j k x y t hj e hx hy ht
    have h := (nLeIff _ _).mp hj
    have ex := cellUnique hx (cells j ((nLeIff _ _).mpr (Nat.le_trans h hn)))
    have kEq := readSub e
    have ky : k≤N := Eq.mpr (congrArg (·≤N) kEq) (Nat.le_trans (Nat.sub_le _ _) hn)
    have ey := cellUnique hy (cells k ((nLeIff _ _).mpr ky))
    have et := cellUnique ht (tab j ((nLtIff _ _).mpr (Nat.lt_trans (Nat.lt_succ_of_le h) (Nat.lt_succ_self _))))
    rw [ex,ey,kEq,et]
    exact Eq.mp (congrArg (Cell c d (j+1)) (catPrefixStep n j)) (tab (j+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ (Nat.lt_succ_of_le h))))
  exact no c d r0 row rEnd

theorem catZeroValue (app:AppendLaw) (origin:CatOriginOut) : cleanCat 0=1 := by
  apply Decidable.byContradiction; intro bad
  apply catTableWitness app 0
  intro a b o step cells
  exact bad (origin a b _ o (cells 0 ((nLeIff _ _).mpr (Nat.le_refl _))))

theorem catSuccValue (app:AppendLaw) (law:CatStepOut) (n:Nat) : cleanCat (n+1)=catPrefix n (n+1) := by
  apply Decidable.byContradiction; intro bad
  apply catTableWitness app (n+1)
  intro a b o step cells
  apply catRowWitness app a b (n+1) n (Nat.le_succ _) cells
  intro c d start row tail
  have hn:NLt n (n+1):=(nLtIff _ _).mpr (Nat.lt_succ_self _)
  exact bad (law a b (n+1) n c d _ _ step hn start row tail (cells (n+1) hn))

theorem catOneValue (app:AppendLaw) (law:CatStepOut) (one:CatOneRow) : cleanCat 1=1 := by
  apply Decidable.byContradiction; intro bad
  apply catTableWitness app 1
  intro a b o step cells
  apply catRowWitness app a b 1 0 (Nat.zero_le _) cells
  intro c d start row tail
  have h:NLt 0 1:=(nLtIff _ _).mpr (Nat.zero_lt_succ _)
  exact bad ((law a b 1 0 c d _ _ step h start row tail (cells 1 h)).trans (one a b c d _ o start row tail))

theorem catTwoValue (app:AppendLaw) (law:CatStepOut) (one:CatOneRow) (two:CatTwoRow) : cleanCat 2=2 := by
  apply Decidable.byContradiction; intro bad
  apply catTableWitness app 2
  intro a b o step cells
  apply catRowWitness app a b 2 1 (Nat.le_succ _) cells
  intro c d start row tail
  have h:NLt 1 2:=(nLtIff _ _).mpr (Nat.lt_succ_self _)
  have b1 : Cell a b 1 1 := Eq.mp (congrArg (Cell a b 1) (catOneValue app law one)) (cells 1 ((nLeIff _ _).mpr (Nat.le_succ _)))
  exact bad ((law a b 2 1 c d _ _ step h start row tail (cells 2 h)).trans (two a b c d _ o b1 start row tail))

theorem catThreeValue (app:AppendLaw) (law:CatStepOut) (one:CatOneRow) (two:CatTwoRow) (three:CatThreeRow) : cleanCat 3=5 := by
  apply Decidable.byContradiction; intro bad
  apply catTableWitness app 3
  intro a b o step cells
  apply catRowWitness app a b 3 2 (Nat.le_succ _) cells
  intro c d start row tail
  have h:NLt 2 3:=(nLtIff _ _).mpr (Nat.lt_succ_self _)
  have b1 : Cell a b 1 1 := Eq.mp (congrArg (Cell a b 1) (catOneValue app law one)) (cells 1 ((nLeIff _ _).mpr (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))
  have b2 : Cell a b 2 2 := Eq.mp (congrArg (Cell a b 2) (catTwoValue app law one two)) (cells 2 ((nLeIff _ _).mpr (Nat.le_succ _)))
  exact bad ((law a b 3 2 c d _ _ step h start row tail (cells 3 h)).trans (three a b c d _ o b1 b2 start row tail))

theorem catFinValue (app:AppendLaw) (law:CatStepOut) (n:Nat) : cleanCat (n+1)=sumNat ((List.finRange (n+1)).map (fun i=>cleanCat i.val*cleanCat (n-i.val))) := (catSuccValue app law n).trans (catRangeEq n).symm

theorem catAntiValue (app:AppendLaw) (law:CatStepOut) (n:Nat) : cleanCat (n+1)=sumNat ((List.Nat.antidiagonal n).map (fun ij=>cleanCat ij.1*cleanCat ij.2)) := by
  change cleanCat (n+1)=sumNat (((List.range (n+1)).map (fun i=>(i,n-i))).map (fun ij=>cleanCat ij.1*cleanCat ij.2))
  rw [bellMapComp,bellRangeRange']
  exact catSuccValue app law n
end Peanlib.ScopeListSum
