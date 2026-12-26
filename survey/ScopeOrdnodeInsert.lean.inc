namespace Peanlib.OrdnodePA
open Ordnode
universe u

theorem cmpSwapCF {α:Type u} [LE α] [DecidableLE α] [@Std.Total α (·≤·)] (x y:α) : cmpLE y x=Ordering.swap (cmpLE x y) := by
  unfold cmpLE
  by_cases xy:x≤y
  · by_cases yx:y≤x
    · rw [if_pos xy,if_pos yx,if_pos yx,if_pos xy];rfl
    · rw [if_neg yx,if_pos xy,if_neg yx];rfl
  · by_cases yx:y≤x
    · rw [if_pos yx,if_neg xy,if_neg xy];rfl
    · exact False.elim ((Std.Total.total (r:=(·≤·)) x y).elim xy yx)

set_option backward.isDefEq.respectTransparency false in
theorem dualInsertPA (c:Cert) {α:Type u} [LE α] [@Std.Total α (·≤·)] [DecidableLE α] (x:α) (t:Ordnode α) :
    Ordnode.dual (Ordnode.insert x t)=@Ordnode.insert αᵒᵈ inferInstance inferInstance x (Ordnode.dual t) := by
  induction t with
  | nil=>rfl
  | node s l y r ihl ihr=>
    change Ordnode.dual (match cmpLE x y with
      | .lt=>Ordnode.balanceL (Ordnode.insert x l) y r
      | .eq=>Ordnode.node s l x r
      | .gt=>Ordnode.balanceR l y (Ordnode.insert x r)) =
      (match cmpLE y x with
      | .lt=>Ordnode.balanceL (@Ordnode.insert αᵒᵈ inferInstance inferInstance x (Ordnode.dual r)) y (Ordnode.dual l)
      | .eq=>Ordnode.node s (Ordnode.dual r) x (Ordnode.dual l)
      | .gt=>Ordnode.balanceR (Ordnode.dual r) y (@Ordnode.insert αᵒᵈ inferInstance inferInstance x (Ordnode.dual l)))
    rw [cmpSwapCF x y]
    cases cmpLE x y with
    | lt=>exact (dualBalanceLPA c _ _ _).trans (congrArg (Ordnode.balanceR (Ordnode.dual r) y) ihl)
    | eq=>rfl
    | gt=>exact (dualBalanceRPA c _ _ _).trans (congrArg (fun p=>Ordnode.balanceL p y (Ordnode.dual l)) ihr)
end Peanlib.OrdnodePA
