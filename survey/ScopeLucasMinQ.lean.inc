namespace Peanlib.ScopeListSum

def llMinQ (p:Nat) := Peanlib.LucasMinFac.cleanMinFac (llQ p)
abbrev LLMinBig := ∀ p n m, NLt 1 p → LLPower p (n+1) → Peanlib.LucasMinFac.MinFacGraph n m → NLt 2 m
abbrev LLMinRem := ∀ n m r, Peanlib.LucasMinFac.MinFacGraph n m → RGraphPA n m r → r=0

theorem llMinQGtValue (app:AppendLaw) (search:Peanlib.LucasMinFac.MinSearchLaws) (law:LLMinBig) (p:Nat) : 2<llMinQ (p+2) := by
  apply (nLtIff _ _).mp
  exact law (p+2) (llQ (p+2)) _ ((nLtIff _ _).mpr (Nat.succ_le_succ (Nat.le_add_left 1 p))) (llPowerWitness app _) (Peanlib.LucasMinFac.minFacGraphValue search _)

theorem llMinFacPos (n:Nat) : 0<Peanlib.LucasMinFac.cleanMinFac n := by
  cases n with
  | zero=>decide
  | succ n=>
    cases n with
    | zero=>decide
    | succ n=>exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (Peanlib.LucasMinFac.cleanMinFacLower _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

theorem llXCastRemZero (q n:Nat) (hq:0<q) (e:n%q=0) :
    llXNatCast q n=llXZero q := by
  cases q with
  | zero=>exact False.elim (Nat.not_lt_zero _ hq)
  | succ q=>exact llXProdEq _ _ (llFinExt _ _ e) rfl

theorem llMinXZeroValue (search:Peanlib.LucasMinFac.MinSearchLaws) (law:LLMinRem) (p:Nat) :
    llXNatCast (llMinQ p) (llQ p)=llXZero (llMinQ p) := by
  exact llXCastRemZero _ _ (llMinFacPos _) (law _ _ _ (Peanlib.LucasMinFac.minFacGraphValue search _) (remGraphPA _ _))
end Peanlib.ScopeListSum
