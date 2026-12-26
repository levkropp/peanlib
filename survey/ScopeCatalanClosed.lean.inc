namespace Peanlib.ScopeListSum
abbrev CatCentralGraph (n z:Nat) := BellChoose (2*n) n z
abbrev CatRowsTotal (a b N:Nat) := ∀ n,NLt n N→NEx fun c=>NEx fun d=>NEx fun z=>NPair (Cell c d 0 0) (NPair (CatRow a b n c d) (Cell c d (n+1) z))
abbrev CatClosedMulLaw := ∀ a b N,Cell a b 0 1→CatStep a b N→CatRowsTotal a b N→∀ i j x y,NLe j i→NLe j N→Cell a b j x→CatCentralGraph j y→(j+1)*x=y
abbrev CatQuotGraph (n m q : Nat) := NPair (m=0 → q=0) (NLt 0 m → NEx fun r=>NPair (NLt r m) (m*q+r=n))
abbrev CatClosedDivLaw := ∀ n x y z,(n+1)*x=y→CatQuotGraph y (n+1) z→x=z

theorem catRowsTotalValue (app:AppendLaw) (a b N:Nat) (cells:CatCells a b N) : CatRowsTotal a b N := by
  intro n hn no
  apply catRowWitness app a b N n (Nat.le_of_lt ((nLtIff _ _).mp hn)) cells
  intro c d start row tail
  apply no c
  intro no'
  apply no' d
  intro no''
  apply no'' (catPrefix n (n+1))
  intro reject
  apply reject start
  intro reject'
  exact reject' row tail

theorem catCentralValue (total:BellFacTotal) (n:Nat) : CatCentralGraph n (Nat.centralBinom n) := bellChooseGraph total (2*n) n

theorem catClosedMulValue (app:AppendLaw) (total:BellFacTotal) (law:CatClosedMulLaw) (n:Nat) : (n+1)*cleanCat n=Nat.centralBinom n := by
  apply Decidable.byContradiction; intro bad
  apply catTableWitness app n
  intro a b origin step cells
  have leN := (nLeIff n n).mpr (Nat.le_refl _)
  exact bad (law a b n origin step (catRowsTotalValue app a b n cells) n n _ _ leN leN (cells n leN) (catCentralValue total n))

theorem catQuotGraphValue (n m : Nat) : CatQuotGraph n m (n/m) := by
  intro reject
  apply reject
  · intro e; cases e; change Nat.div n 0 = 0; unfold Nat.div; rw [dif_neg (Nat.lt_irrefl 0)]
  · intro hp none
    have p := (nLtIff _ _).mp hp
    apply none (n%m)
    intro fail
    exact fail ((nLtIff _ _).mpr (Nat.mod_lt n p)) (splitNat p n)

theorem catClosedDivValue (app:AppendLaw) (total:BellFacTotal) (mulLaw:CatClosedMulLaw) (divLaw:CatClosedDivLaw) (n:Nat) : cleanCat n=Nat.centralBinom n/(n+1) :=
  divLaw n _ _ _ (catClosedMulValue app total mulLaw n) (catQuotGraphValue _ _)
end Peanlib.ScopeListSum
