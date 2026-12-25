namespace Peanlib.ScopeListSum

abbrev ConvStep (m n k a b L : Nat) :=
  ∀ i j x y w : Nat,NLt i L→i+j=k→Cell a b i x→ChooseGraph m i y→ChooseGraph n j w→Cell a b (i+1) (x+y*w)
abbrev ConvGraph (m n k L e : Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 0)
  (NPair (ConvStep m n k a b L) (Cell a b L e))
abbrev ConvLaw := ∀ n m k e : Nat,ConvGraph m n k (k+1) e→ChooseGraph (m+n) k e
abbrev ConvTotalLaw := ∀ m n k L : Nat,NLe L (k+1)→NEx (ConvGraph m n k L)
abbrev ConvPascalLaw := ∀ m n k x y z : Nat,ConvGraph m n k (k+1) x→ConvGraph m n (k+1) (k+2) y→
  ConvGraph (m+1) n (k+1) (k+2) z→z=x+y

def convPrefix (m n k : Nat) : Nat→Nat := prefixSum (fun i=>CleanChoose m i * CleanChoose n (k-i))
def convSum (m n k : Nat) : Nat := sumNat ((List.Nat.antidiagonal k).map fun p=>CleanChoose m p.1 * CleanChoose n p.2)

theorem convPrefixEq (m n k : Nat) : convSum m n k=convPrefix m n k (k+1) :=
  congrArg sumNat (sigmaMapComp (fun i=>(i,k-i)) (fun p=>CleanChoose m p.1*CleanChoose n p.2) (List.range (k+1)))

theorem convGraphValue (app : AppendLaw) (total : FacTotal) (m n k L : Nat) :
    ConvGraph m n k L (convPrefix m n k L) := by
  intro reject
  let g := fun i : Nat=>CleanChoose m i*CleanChoose n (k-i)
  let f := prefixSum g
  apply tableExists app f (L+1)
  intro a ha
  apply ha
  intro b tf
  have step : ConvStep m n k a b L := by
    intro i j x y w hi hj hx hy hw
    have il := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ey := (Peanlib.Compare.nChooseIff total m i y).mp hy
    have ew := ((Peanlib.Compare.nChooseIff total n j w).mp hw).trans (congrArg (CleanChoose n) (readSub hj))
    have e : x+y*w=f (i+1) := (congrArg₂ Nat.add ex (congrArg₂ Nat.mul ey ew)).trans (prefixSumStep g i).symm
    exact Eq.mpr (congrArg (Cell a b (i+1)) e) (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
  exact reject a (fun r=>r b (fun no=>no (firstCell tf) (fun no'=>no' step (lastCell tf))))

theorem convValue (app : AppendLaw) (total : FacTotal) (law : ConvLaw) (m n k : Nat) :
    CleanChoose (m+n) k=convSum m n k :=
  ((Peanlib.Compare.nChooseIff total _ _ _).mp (law n m k _ (convGraphValue app total m n k (k+1)))).symm.trans
    (convPrefixEq m n k).symm

theorem chooseSquareSum (app : AppendLaw) (total : FacTotal) (law : ConvLaw) (symm : ChooseSymmLaw) (n : Nat) :
    prefixSum (fun i=>Nat.pow (CleanChoose n i) 2) (n+1)=CleanChoose (2*n) n := by
  have e : ∀ i,i<n+1→Nat.pow (CleanChoose n i) 2=CleanChoose n i * CleanChoose n (n-i) := by
    intro i hi
    have sym := rowReflectValue total symm n i (n-i) (addSub (Nat.le_of_lt_succ hi))
    change 1*CleanChoose n i*CleanChoose n i=CleanChoose n i*CleanChoose n (n-i)
    exact congrArg₂ Nat.mul (Nat.one_mul _) sym
  exact (prefixSumCongrOn _ _ (n+1) e).trans ((convPrefixEq n n n).symm.trans
    ((convValue app total law n n n).symm.trans (congrArg (fun t=>CleanChoose t n) (twoMulValue n).symm)))

end Peanlib.ScopeListSum
