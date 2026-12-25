namespace Peanlib.ScopeListSum

abbrev GaussStep (a b L : Nat) := ∀ i x : Nat,NLt i L→Cell a b i x→Cell a b (i+1) (x+i)
abbrev GaussDoubleLaw := ∀ a b L n e : Nat,Cell a b 0 0→Cell a b (n+1) e→NLe (n+1) L→GaussStep a b L→
  e*2=(n+1)*n
abbrev GaussQuotLaw := ∀ n e : Nat,e*2=(n+1)*n→QGraphPA ((n+1)*n) 2 e

theorem gaussDoubleValue (app : AppendLaw) (law : GaussDoubleLaw) (n : Nat) :
    prefixSum id n*2=n*(n-1) := by
  cases n with
  | zero => rfl
  | succ n =>
    apply Decidable.byContradiction
    intro bad
    let f := prefixSum id
    apply tableExists app f (n+2)
    intro a ha
    apply ha
    intro b tf
    have step : GaussStep a b (n+1) := by
      intro i x hi hx
      have il := (nLtIff _ _).mp hi
      have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
      have e : x+i=f (i+1) := (congrArg (·+i) ex).trans (prefixSumStep id i).symm
      exact Eq.mpr (congrArg (Cell a b (i+1)) e) (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
    exact bad (law a b (n+1) n _ (firstCell tf) (lastCell tf) ((nLeIff _ _).mpr (Nat.le_refl _)) step)

theorem gaussQuotValue (app : AppendLaw) (law : GaussDoubleLaw) (quot : GaussQuotLaw) (n : Nat) :
    prefixSum id n=n*(n-1)/2 := by
  cases n with
  | zero => rfl
  | succ n =>
    exact (quotientFromGraph ((n+1)*n) 2 (prefixSum id (n+1)) (Nat.succ_pos 1)
      (quot n _ (gaussDoubleValue app law (n+1)))).symm

end Peanlib.ScopeListSum
