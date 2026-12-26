namespace Peanlib.ScopeListSum
abbrev UniformFacGraph := Peanlib.Compare.nFac
abbrev UniformPowerGraph (a n x : Nat) := Peanlib.Compare.nTrace (fun _ x=>x*a) n x
abbrev UniformPowerTotal := ∀ a n,NEx (UniformPowerGraph a n)
abbrev UniformQuotGraph (n m q : Nat) := NPair (m=0 → q=0) (NLt 0 m → NEx fun r=>NPair (NLt r m) (m*q+r=n))
abbrev UniformBalanceLaw := ∀ a b m n fn,n≠0→UniformFacGraph n fn→Cell a b 0 1→UniformStep a b m n→∀ i,NLe i m→∀ u v w y,Cell a b i u→UniformPowerGraph fn i v→UniformFacGraph i w→UniformFacGraph (i*n) y→u*v*w=y
abbrev UniformQuotLaw := ∀ n m fn st pow fac factotal q,UniformFacGraph n fn→UniformPowerGraph fn m pow→UniformFacGraph m fac→st*pow*fac=factotal→UniformQuotGraph factotal (pow*fac) q→st=q

theorem uniformFacNativeEq (n : Nat) : Nat.factorial n=Peanlib.Compare.facNat n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (n.succ*·) ih

theorem uniformFacGraphValue (total:BellFacTotal) (n:Nat) : UniformFacGraph n (Nat.factorial n) := (Peanlib.Compare.nFactorialIff total n _).mpr (uniformFacNativeEq n)

theorem uniformPowerGraphValue (total:UniformPowerTotal) (a n:Nat) : UniformPowerGraph a n (Nat.pow a n) := (Peanlib.Compare.nPowerIff total a n _).mpr rfl

theorem uniformQuotGraphValue (n m : Nat) : UniformQuotGraph n m (n/m) := by
  intro reject
  apply reject
  · intro e; cases e; change Nat.div n 0 = 0; unfold Nat.div; rw [dif_neg (Nat.lt_irrefl 0)]
  · intro hp none
    have p := (nLtIff _ _).mp hp
    apply none (n%m)
    intro fail
    exact fail ((nLtIff _ _).mpr (Nat.mod_lt n p)) (splitNat p n)

theorem uniformProductBalanceValue (app:AppendLaw) (total:BellFacTotal) (powTotal:UniformPowerTotal) (law:UniformBalanceLaw) (m n:Nat) (hn:n≠0) : uniformProduct m n*Nat.pow (Nat.factorial n) m*Nat.factorial m=Nat.factorial (m*n) := by
  apply Decidable.byContradiction; intro bad
  apply uniformTableWitness app total m n
  intro a b origin step cells
  have hm := (nLeIff m m).mpr (Nat.le_refl _)
  exact bad (law a b m n _ hn (uniformFacGraphValue total n) origin step m hm _ _ _ _ (cells m hm) (uniformPowerGraphValue powTotal (Nat.factorial n) m) (uniformFacGraphValue total m) (uniformFacGraphValue total (m*n)))

theorem uniformBellBalanceValue (app:AppendLaw) (total:BellFacTotal) (powTotal:UniformPowerTotal) (law:UniformBalanceLaw) (m n:Nat) (hn:n≠0) : cleanUniformBell m n*Nat.pow (Nat.factorial n) m*Nat.factorial m=Nat.factorial (m*n) := by
  rw [uniformBellProductEq]
  exact uniformProductBalanceValue app total powTotal law m n hn

theorem uniformBellQuotValue (app:AppendLaw) (total:BellFacTotal) (powTotal:UniformPowerTotal) (law:UniformBalanceLaw) (quot:UniformQuotLaw) (m n:Nat) (hn:n≠0) : cleanUniformBell m n=Nat.factorial (m*n)/(Nat.pow (Nat.factorial n) m*Nat.factorial m) :=
  quot n m _ _ _ _ _ _ (uniformFacGraphValue total n) (uniformPowerGraphValue powTotal (Nat.factorial n) m) (uniformFacGraphValue total m) (uniformBellBalanceValue app total powTotal law m n hn) (uniformQuotGraphValue _ _)
end Peanlib.ScopeListSum
