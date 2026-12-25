namespace Peanlib.ScopeListSum

def antiChooseAdd (d n : Nat) : Nat := sumNat ((List.Nat.antidiagonal n).map (fun ij=>CleanChoose (d+ij.2) d))

theorem chooseAntiPrefix (app : AppendLaw) (total : FacTotal) (law : ChoosePrefixLaw) (d n : Nat) :
    antiChooseAdd d n=CleanChoose (d+n+1) (d+1) := by
  unfold antiChooseAdd
  have e := congrArg sumNat (sigmaMapComp (fun i=>(i,n-i)) (fun ij=>CleanChoose (d+ij.2) d) (List.range (n+1)))
  refine e.trans ((prefixSumMirror (fun i=>CleanChoose (d+i) d) n).trans ?_)
  exact (prefixSumCongr (fun i=>CleanChoose (d+i) d) (fun i=>CleanChoose (i+d) d)
    (fun i=>congrArg (fun t=>CleanChoose t d) (Nat.add_comm d i)) (n+1)).trans
    ((prefixSumChooseAdd app total law n d).trans (congrArg (fun t=>CleanChoose (t+1) (d+1)) (Nat.add_comm n d)))

end Peanlib.ScopeListSum
