namespace Peanlib.ScopeListSum
abbrev SchHalf (a b K:Nat) := ∀ i,NLe i K→NLt 0 i→NEx fun p=>Cell a b i (2*p)
abbrev SchInteriorRow (a b h e f : Nat) := ∀ i r x y t,NLt i h→i+r=h→Cell a b (i+1) (2*x)→Cell a b r (2*y)→Cell e f i t→Cell e f (i+1) (t+x*y)
abbrev SchSmallRecurLaw := ∀ a b N h c d e f halfVal nextVal smallSum endFull,SchStep a b N→NLt (h+1) N→Cell a b 0 1→Cell a b (h+1) (2*halfVal)→SchHalf a b (h+1)→Cell c d 0 0→SchRow a b (h+1) c d→Cell e f 0 0→SchInteriorRow a b h e f→Cell e f h smallSum→Cell c d (h+2) endFull→Cell a b (h+2) (2*nextVal)→nextVal=3*halfVal+2*smallSum

def schSmallPrefix (h i:Nat) := sumNat ((List.range' 1 i).map (fun j=>cleanSmall (j+1)*cleanSmall (h+2-j)))

theorem schSmallPrefixStep (h i:Nat) : schSmallPrefix h (i+1)=schSmallPrefix h i+cleanSmall (i+2)*cleanSmall (h+1-i) := by
  unfold schSmallPrefix
  rw [bellRangeSnoc,bellMapAppend,bellSumAppend,Nat.add_comm 1 i]
  change sumNat ((List.range' 1 i).map (fun j=>cleanSmall (j+1)*cleanSmall (h+2-j)))+(cleanSmall (i+2)*cleanSmall ((h+1).succ-i.succ)+0)=_
  rw [Nat.succ_sub_succ,Nat.add_zero] <;> rfl

theorem schHalfGraph (app:AppendLaw) (even:SchEvenLaw) (quot:SchQuotDvd) (a b N K:Nat) (hKN:K≤N) (cells:SchCells a b N) : SchHalf a b K := by
  intro i hi hp no
  have leN := (nLeIff _ _).mpr (Nat.le_trans ((nLeIff _ _).mp hi) hKN)
  exact no (cleanSmall (i+1)) (Eq.mpr (congrArg (Cell a b i) (schSmallDoubleValue app even quot i (Nat.ne_of_gt ((nLtIff _ _).mp hp)))) (cells i leN))

theorem schSmallRowWitness (app:AppendLaw) (even:SchEvenLaw) (quot:SchQuotDvd) (a b N h:Nat) (hh:h+1≤N) (cells:SchCells a b N) (no:∀ e f,Cell e f 0 0→SchInteriorRow a b h e f→Cell e f h (schSmallPrefix h h)→False) : False := by
  apply tableExists app (schSmallPrefix h) (h+1)
  intro e ne
  apply ne
  intro f tab
  have r0 := tab 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have rEnd := tab h ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have row : SchInteriorRow a b h e f := by
    intro i r x y t hi eq hx hy ht
    have il := (nLtIff _ _).mp hi
    have hri : r≤h := Eq.mp (congrArg (r≤·) eq) ((Nat.le_add_left _ _))
    have rp : 0<r := by
      cases r with
      | zero => exact False.elim (Nat.ne_of_lt il eq)
      | succ r => exact Nat.zero_lt_succ _
    have acell := cells (i+1) ((nLeIff _ _).mpr (Nat.le_trans (Nat.le_of_lt (Nat.succ_lt_succ il)) hh))
    have bcell := cells r ((nLeIff _ _).mpr (Nat.le_trans hri (Nat.le_trans (Nat.le_succ _) hh)))
    have ex := Peanlib.Compare.mulCancel (Nat.zero_lt_succ 1) ((cellUnique hx acell).trans (schSmallDoubleValue app even quot (i+1) (fun h=>Nat.noConfusion h)).symm)
    have ey := Peanlib.Compare.mulCancel (Nat.zero_lt_succ 1) ((cellUnique hy bcell).trans (schSmallDoubleValue app even quot r (Nat.ne_of_gt rp)).symm)
    have et := cellUnique ht (tab i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have er : r+1=h+1-i := readSub ((Nat.add_succ i r).trans (congrArg Nat.succ eq))
    rw [ex,ey,er,et]
    exact Eq.mp (congrArg (Cell e f (i+1)) (schSmallPrefixStep h i)) (tab (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
  exact no e f r0 row rEnd

theorem schSmallInteriorValue (app:AppendLaw) (even:SchEvenLaw) (quot:SchQuotDvd) (law:SchSmallRecurLaw) (h:Nat) : cleanSmall (h+3)=3*cleanSmall (h+2)+2*schSmallPrefix h h := by
  apply Decidable.byContradiction; intro bad
  apply schTableWitness app (h+2)
  intro a b o step cells
  apply schRowWitness app a b (h+2) (h+1) (Nat.le_succ _) cells
  intro c d start row tail
  apply schSmallRowWitness app even quot a b (h+2) h (Nat.le_succ _) cells
  intro e f start' row' tail'
  have bK : Cell a b (h+1) (2*cleanSmall (h+2)) := Eq.mpr (congrArg (Cell a b (h+1)) (schSmallDoubleValue app even quot (h+1) (fun h=>Nat.noConfusion h))) (cells (h+1) ((nLeIff _ _).mpr (Nat.le_succ _)))
  have bL : Cell a b (h+2) (2*cleanSmall (h+3)) := Eq.mpr (congrArg (Cell a b (h+2)) (schSmallDoubleValue app even quot (h+2) (fun h=>Nat.noConfusion h))) (cells (h+2) ((nLeIff _ _).mpr (Nat.le_refl _)))
  exact bad (law a b (h+2) h c d e f _ _ _ _ step ((nLtIff _ _).mpr (Nat.lt_succ_self _)) o bK (schHalfGraph app even quot a b (h+2) (h+1) (Nat.le_succ _) cells) start row start' row' tail' tail bL)

def schSmallInteriorSum (n:Nat) := sumNat ((List.range' 1 ((n-1)-1)).map (fun j=>cleanSmall (j+1)*cleanSmall (n-j)))

theorem schSmallRecurValue (app:AppendLaw) (even:SchEvenLaw) (quot:SchQuotDvd) (law:SchSmallRecurLaw) (n:Nat) (h:1<n) : cleanSmall (n+1)=3*cleanSmall n+2*schSmallInteriorSum n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n =>
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ h)
    | succ n => exact schSmallInteriorValue app even quot law n
end Peanlib.ScopeListSum
