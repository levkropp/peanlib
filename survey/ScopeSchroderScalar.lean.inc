namespace Peanlib.ScopeListSum
abbrev SchRec (n:Nat) := (y:Nat)→InvImage (fun x y : Nat=>x<y) (fun x : Nat=>x) y n→Nat

def cleanLargeStep : (n : Nat)→SchRec n→Nat
 | 0,_=>1
 | n+1,rec=>rec n (Nat.lt_succ_self _) + sumNat ((List.finRange (n+1)).map (fun i=>rec i.val i.isLt*rec (n-i.val) (Nat.lt_succ_of_le (Nat.sub_le _ _))))

def cleanLarge := WellFounded.Nat.fix (fun x:Nat=>x) cleanLargeStep

theorem schGoSucc (fuel n : Nat) (h:n+1<fuel+1) : WellFounded.Nat.fix.go (fun x : Nat=>x) cleanLargeStep (fuel+1) (n+1) h =
    WellFounded.Nat.fix.go (fun x : Nat=>x) cleanLargeStep fuel n (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt_succ h)) + sumNat ((List.finRange (n+1)).map (fun i=>WellFounded.Nat.fix.go (fun x : Nat=>x) cleanLargeStep fuel i.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ h))*WellFounded.Nat.fix.go (fun x : Nat=>x) cleanLargeStep fuel (n-i.val) (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.sub_le _ _)) (Nat.le_of_lt_succ h)))) := rfl

theorem schGoCongr (f g n : Nat) (hf:n<f) (hg:n<g) : WellFounded.Nat.fix.go (fun x : Nat=>x) cleanLargeStep f n hf=WellFounded.Nat.fix.go (fun x : Nat=>x) cleanLargeStep g n hg := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hg)
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [schGoSucc,schGoSucc]
        have e := ih g n (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt_succ hf)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt_succ hg))
        rw [e]
        apply congrArg (_+·)
        apply congrArg sumNat
        apply bellMapCongr
        intro i hi
        rw [ih g i.val _ _,ih g (n-i.val) _ _]

theorem schFuel (f n : Nat) (h:n<f) : cleanLarge n=WellFounded.Nat.fix.go (fun x : Nat=>x) cleanLargeStep f n h := by
  unfold cleanLarge WellFounded.Nat.fix
  exact schGoCongr _ _ _ _ _

theorem cleanLargeZero : cleanLarge 0=1 := (schFuel 1 0 (Nat.zero_lt_succ _)).trans rfl

theorem cleanLargeSucc (n : Nat) : cleanLarge (n+1)=cleanLarge n+sumNat ((List.finRange (n+1)).map (fun i=>cleanLarge i.val*cleanLarge (n-i.val))) := by
  have e:=schFuel (n+2) (n+1) (Nat.lt_succ_self _)
  rw [schGoSucc] at e
  apply e.trans
  rw [← schFuel (n+1) n (Nat.lt_succ_self _)]
  apply congrArg (cleanLarge n+·)
  apply congrArg sumNat
  apply bellMapCongr
  intro i hi
  rw [← schFuel (n+1) i.val i.isLt,← schFuel (n+1) (n-i.val) (Nat.lt_succ_of_le (Nat.sub_le _ _))]

theorem schFinLoopMapVal (n k : Nat) (h:k≤n) (acc:List (Fin n)) : (Fin.foldr.loop n (fun x l=>x::l) k h acc).map Fin.val=List.range.loop k (acc.map Fin.val) := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    change (Fin.foldr.loop n (fun x l=>x::l) k _ (⟨k,h⟩::acc)).map Fin.val=List.range.loop k (k::acc.map Fin.val)
    exact ih (Nat.le_of_lt h) (⟨k,h⟩::acc)

theorem schFinRangeMapVal (n:Nat) : (List.finRange n).map Fin.val=List.range n := schFinLoopMapVal n n (Nat.le_refl _) []

def schPrefix (n j:Nat) := sumNat ((List.range' 0 j).map (fun i=>cleanLarge i*cleanLarge (n-i)))

theorem schRangeEq (n:Nat) : sumNat ((List.finRange (n+1)).map (fun i=>cleanLarge i.val*cleanLarge (n-i.val)))=schPrefix n (n+1) := by
  unfold schPrefix
  rw [← bellRangeRange']
  rw [← schFinRangeMapVal]
  exact congrArg sumNat (bellMapComp Fin.val (fun i=>cleanLarge i*cleanLarge (n-i)) _).symm

theorem schPrefixStep (n j:Nat) : schPrefix n (j+1)=schPrefix n j+cleanLarge j*cleanLarge (n-j) := by
  unfold schPrefix
  rw [bellRangeSnoc,Nat.zero_add,bellMapAppend,bellSumAppend]
  exact congrArg (sumNat ((List.range' 0 j).map (fun i=>cleanLarge i*cleanLarge (n-i)))+·) (Nat.add_zero _)

abbrev SchRow (a b n c d:Nat) := ∀ j k x y t,NLe j n→j+k=n→Cell a b j x→Cell a b k y→Cell c d j t→Cell c d (j+1) (t+x*y)
abbrev SchStep (a b N:Nat) := ∀ n c d z x,NLt n N→Cell a b n x→Cell c d 0 0→SchRow a b n c d→Cell c d (n+1) z→Cell a b (n+1) (x+z)
abbrev SchCells (a b N:Nat) := ∀ n,NLe n N→Cell a b n (cleanLarge n)
abbrev SchOriginOut := ∀ a b x,Cell a b 0 1→Cell a b 0 x→x=1
abbrev SchStepOut := ∀ a b N n c d z x q,SchStep a b N→NLt n N→Cell a b n x→Cell c d 0 0→SchRow a b n c d→Cell c d (n+1) z→Cell a b (n+1) q→q=x+z
abbrev SchOneRow := ∀ a b c d z,Cell a b 0 1→Cell c d 0 0→SchRow a b 0 c d→Cell c d 1 z→z=1
abbrev SchTwoRow := ∀ a b c d z,Cell a b 0 1→Cell a b 1 2→Cell c d 0 0→SchRow a b 1 c d→Cell c d 2 z→z=4

theorem schRowRead (a b N n c d:Nat) (hn:n≤N) (cells:SchCells a b N) (start:Cell c d 0 0) (row:SchRow a b n c d) : ∀ j,j≤n+1→Cell c d j (schPrefix n j) := by
  intro j; induction j with
  | zero => intro _; exact start
  | succ j ih =>
    intro h
    have hj:=Nat.le_of_succ_le_succ h
    have e : j+(n-j)=n := addSub hj
    have hc := cells (n-j) ((nLeIff _ _).mpr (Nat.le_trans (Nat.sub_le _ _) hn))
    have cj := cells j ((nLeIff _ _).mpr (Nat.le_trans hj hn))
    have hp := ih (Nat.le_trans hj (Nat.le_succ _))
    exact Eq.mpr (congrArg (Cell c d (j+1)) (schPrefixStep n j)) (row j (n-j) _ _ _ ((nLeIff _ _).mpr hj) e cj hc hp)

theorem schTableWitness (app:AppendLaw) (N:Nat) (no:∀ a b,Cell a b 0 1→SchStep a b N→SchCells a b N→False) : False := by
  apply tableExists app cleanLarge (N+1)
  intro a na
  apply na
  intro b tab
  have cells : SchCells a b N := fun n h=>tab n ((nLtIff _ _).mpr (Nat.lt_succ_of_le ((nLeIff _ _).mp h)))
  have start : Cell a b 0 1 := Eq.mp (congrArg (Cell a b 0) cleanLargeZero) (cells 0 ((nLeIff _ _).mpr (Nat.zero_le _)))
  have step : SchStep a b N := by
    intro n c d z x hn hx r0 row tail
    have ni := (nLtIff _ _).mp hn
    have t := schRowRead a b N n c d (Nat.le_of_lt ni) cells r0 row (n+1) (Nat.le_refl _)
    have e := cellUnique tail t
    have ex := cellUnique hx (cells n ((nLeIff _ _).mpr (Nat.le_of_lt ni)))
    exact Eq.mp (congrArg (Cell a b (n+1)) ((cleanLargeSucc n).trans (congrArg (cleanLarge n+·) (schRangeEq n)) |>.trans (congrArg (·+schPrefix n (n+1)) ex.symm) |>.trans (congrArg (x+·) e.symm))) (cells (n+1) hn)
  exact no a b start step cells

theorem schRowWitness (app:AppendLaw) (a b N n:Nat) (hn:n≤N) (cells:SchCells a b N) (no:∀ c d,Cell c d 0 0→SchRow a b n c d→Cell c d (n+1) (schPrefix n (n+1))→False) : False := by
  apply tableExists app (schPrefix n) (n+2)
  intro c nc
  apply nc
  intro d tab
  have r0 := tab 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have rEnd := tab (n+1) ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have row : SchRow a b n c d := by
    intro j k x y t hj e hx hy ht
    have h := (nLeIff _ _).mp hj
    have ex := cellUnique hx (cells j ((nLeIff _ _).mpr (Nat.le_trans h hn)))
    have kEq := readSub e
    have ky : k≤N := Eq.mpr (congrArg (·≤N) kEq) (Nat.le_trans (Nat.sub_le _ _) hn)
    have ey := cellUnique hy (cells k ((nLeIff _ _).mpr ky))
    have et := cellUnique ht (tab j ((nLtIff _ _).mpr (Nat.lt_trans (Nat.lt_succ_of_le h) (Nat.lt_succ_self _))))
    rw [ex,ey,kEq,et]
    exact Eq.mp (congrArg (Cell c d (j+1)) (schPrefixStep n j)) (tab (j+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ (Nat.lt_succ_of_le h))))
  exact no c d r0 row rEnd

theorem schZeroValue (app:AppendLaw) (origin:SchOriginOut) : cleanLarge 0=1 := by
  apply Decidable.byContradiction; intro bad
  apply schTableWitness app 0
  intro a b o step cells
  exact bad (origin a b _ o (cells 0 ((nLeIff _ _).mpr (Nat.le_refl _))))

theorem schSuccValue (app:AppendLaw) (law:SchStepOut) (n:Nat) : cleanLarge (n+1)=cleanLarge n+schPrefix n (n+1) := by
  apply Decidable.byContradiction; intro bad
  apply schTableWitness app (n+1)
  intro a b o step cells
  apply schRowWitness app a b (n+1) n (Nat.le_succ _) cells
  intro c d start row tail
  have hn:NLt n (n+1):=(nLtIff _ _).mpr (Nat.lt_succ_self _)
  exact bad (law a b (n+1) n c d _ _ _ step hn (cells n ((nLeIff _ _).mpr (Nat.le_succ _))) start row tail (cells (n+1) hn))

theorem schOneValue (app:AppendLaw) (law:SchStepOut) (one:SchOneRow) : cleanLarge 1=2 := by
  apply Decidable.byContradiction; intro bad
  apply schTableWitness app 1
  intro a b o step cells
  apply schRowWitness app a b 1 0 (Nat.zero_le _) cells
  intro c d start row tail
  have h:NLt 0 1:=(nLtIff _ _).mpr (Nat.zero_lt_succ _)
  exact bad ((law a b 1 0 c d _ 1 _ step h o start row tail (cells 1 h)).trans (congrArg (1+·) (one a b c d _ o start row tail)))

theorem schTwoValue (app:AppendLaw) (law:SchStepOut) (one:SchOneRow) (two:SchTwoRow) : cleanLarge 2=6 := by
  apply Decidable.byContradiction; intro bad
  apply schTableWitness app 2
  intro a b o step cells
  apply schRowWitness app a b 2 1 (Nat.le_succ _) cells
  intro c d start row tail
  have h:NLt 1 2:=(nLtIff _ _).mpr (Nat.lt_succ_self _)
  have b1 : Cell a b 1 2 := Eq.mp (congrArg (Cell a b 1) (schOneValue app law one)) (cells 1 ((nLeIff _ _).mpr (Nat.le_succ _)))
  exact bad ((law a b 2 1 c d _ 2 _ step h b1 start row tail (cells 2 h)).trans (congrArg (2+·) (two a b c d _ o b1 start row tail)))

abbrev SchDvd (a b : Nat) := NEx fun q=>a*q=b
abbrev SchRowsTotal (a b N:Nat) := ∀ n,NLt n N→NEx fun c=>NEx fun d=>NEx fun z=>NPair (Cell c d 0 0) (NPair (SchRow a b n c d) (Cell c d (n+1) z))
abbrev SchEvenLaw := ∀ a b N,Cell a b 0 1→SchStep a b N→SchRowsTotal a b N→∀ i j x,NLe j i→NLe j N→NLt 0 j→Cell a b j x→SchDvd 2 x

theorem schRowsTotalValue (app:AppendLaw) (a b N:Nat) (cells:SchCells a b N) : SchRowsTotal a b N := by
  intro n hn no
  apply schRowWitness app a b N n (Nat.le_of_lt ((nLtIff _ _).mp hn)) cells
  intro c d start row tail
  apply no c
  intro no'
  apply no' d
  intro no''
  apply no'' (schPrefix n (n+1))
  intro reject
  apply reject start
  intro reject'
  exact reject' row tail

theorem schEvenGraph (app:AppendLaw) (law:SchEvenLaw) (n:Nat) (hn:n≠0) : SchDvd 2 (cleanLarge n) := by
  intro bad
  apply schTableWitness app n
  intro a b o step cells
  have leN := (nLeIff n n).mpr (Nat.le_refl _)
  exact law a b n o step (schRowsTotalValue app a b n cells) n n _ leN leN ((nLtIff _ _).mpr (Nat.pos_of_ne_zero hn)) (cells n leN) bad

theorem schEvenValue (app:AppendLaw) (law:SchEvenLaw) (n:Nat) (hn:n≠0) : ∃ r:Nat,cleanLarge n=r+r := by
  obtain ⟨r,e⟩ := (Peanlib.Compare.nDvdIff 2 (cleanLarge n)).mp (schEvenGraph app law n hn)
  exact ⟨r,e.trans ((Nat.succ_mul 1 r).trans (congrArg (·+r) (Nat.one_mul _)))⟩

def cleanSmall : Nat→Nat
 | 0=>1
 | 1=>1
 | n+1=>cleanLarge n/2

theorem schSmallSucc (n:Nat) (hn:n≠0) : cleanSmall (n+1)=cleanLarge n/2 := by cases n with | zero => exact False.elim (hn rfl) | succ n => rfl

abbrev SchQuotGraph (n m q : Nat) := NPair (m=0 → q=0) (NLt 0 m → NEx fun r=>NPair (NLt r m) (m*q+r=n))
abbrev SchQuotUnique := ∀ n m q p, SchQuotGraph n m q→SchQuotGraph n m p→q=p
abbrev SchQuotDvd := ∀ m n q,SchDvd m n→SchQuotGraph n m q→m*q=n

theorem schQuotGraphValue (n m : Nat) : SchQuotGraph n m (n/m) := by
  intro reject
  apply reject
  · intro e; cases e; change Nat.div n 0 = 0; unfold Nat.div; rw [dif_neg (Nat.lt_irrefl 0)]
  · intro hp none
    have p := (nLtIff _ _).mp hp
    apply none (n%m)
    intro fail
    exact fail ((nLtIff _ _).mpr (Nat.mod_lt n p)) (splitNat p n)

theorem schSmallSuccValue (law:SchQuotUnique) (n:Nat) (hn:n≠0) : cleanSmall (n+1)=cleanLarge n/2 :=
  law (cleanLarge n) 2 _ _ (Eq.mpr (congrArg (SchQuotGraph (cleanLarge n) 2) (schSmallSucc n hn)) (schQuotGraphValue _ _)) (schQuotGraphValue _ _)

theorem schSmallDoubleValue (app:AppendLaw) (even:SchEvenLaw) (law:SchQuotDvd) (n:Nat) (hn:n≠0) : 2*cleanSmall (n+1)=cleanLarge n := by
  rw [schSmallSucc n hn]
  exact law 2 (cleanLarge n) _ (schEvenGraph app even n hn) (schQuotGraphValue _ _)
theorem schTwoMul (r:Nat) : 2*r=r+r := (Nat.succ_mul 1 r).trans (congrArg (·+r) (Nat.one_mul _))
def schEvenDec (x:Nat) : Decidable (∃ r:Nat,x=r+r) :=
  @decidable_of_decidable_of_iff (2∣x) (∃ r:Nat,x=r+r) (Peanlib.ValuationView.cleanDvd 2 x)
    ⟨fun ⟨r,e⟩=>⟨r,e.trans (schTwoMul r)⟩,fun ⟨r,e⟩=>⟨r,e.trans (schTwoMul r).symm⟩⟩
end Peanlib.ScopeListSum
