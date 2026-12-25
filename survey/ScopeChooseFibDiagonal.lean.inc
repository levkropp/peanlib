namespace Peanlib.ScopeListSum

abbrev DiagStep (n a b L : Nat) := ∀ i x j y : Nat,NLt i L→i+j=n→Cell a b i x→ChooseGraph i j y→Cell a b (i+1) (x+y)
abbrev DiagGraph (n L e : Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 0)
  (NPair (DiagStep n a b L) (Cell a b L e))
abbrev DiagFibLaw := ∀ n e : Nat,DiagGraph n (n+1) e→FibGraph (n+1) e
abbrev DiagTotalLaw := ∀ n L : Nat,NLe L (n+1)→NEx (DiagGraph n L)
abbrev DiagRecLaw := ∀ n x y z : Nat,DiagGraph n (n+1) x→DiagGraph (n+1) (n+2) y→DiagGraph (n+2) (n+3) z→z=x+y

def diagSum (n : Nat) : Nat := sumNat ((List.Nat.antidiagonal n).map (fun p=>CleanChoose p.1 p.2))
def diagPrefix (n : Nat) : Nat→Nat := prefixSum (fun i=>CleanChoose i (n-i))

theorem diagPrefixEq (n : Nat) : diagSum n=diagPrefix n (n+1) :=
  congrArg sumNat (sigmaMapComp (fun i=>(i,n-i)) (fun p=>CleanChoose p.1 p.2) (List.range (n+1)))

theorem diagGraphValue (app : AppendLaw) (total : FacTotal) (n L : Nat) :
    DiagGraph n L (diagPrefix n L) := by
  intro reject
  let g := fun i : Nat=>CleanChoose i (n-i)
  let f := prefixSum g
  apply tableExists app f (L+1)
  intro a ha
  apply ha
  intro b tf
  have step : DiagStep n a b L := by
    intro i x j y hi hj hx hy
    have il := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ey := ((Peanlib.Compare.nChooseIff total i j y).mp hy).trans
      (congrArg (CleanChoose i) (readSub hj))
    have e : x+y=f (i+1) := (congrArg₂ Nat.add ex ey).trans (prefixSumStep g i).symm
    exact Eq.mpr (congrArg (Cell a b (i+1)) e) (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
  exact reject a (fun r=>r b (fun no=>no (firstCell tf) (fun no'=>no' step (lastCell tf))))

theorem diagFibValue (app : AppendLaw) (total : FacTotal) (fibTotal : FibTotal)
    (law : DiagFibLaw) (n : Nat) : CleanFib (n+1)=diagSum n :=
  ((Peanlib.Compare.nFibIff fibTotal (n+1) _).mp (law n _ (diagGraphValue app total n (n+1)))).symm.trans
    (diagPrefixEq n).symm

end Peanlib.ScopeListSum
