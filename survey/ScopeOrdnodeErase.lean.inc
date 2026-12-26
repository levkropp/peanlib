namespace Peanlib.OrdnodePA
open Ordnode
universe u

theorem balanceSzDualPA (c:Cert) {α:Type u} {l r:Ordnode α}
  (h:(∃ l',Ordnode.Raised l.size l'∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r' r.size∧Ordnode.BalancedSz l.size r') :
  (∃ l',Ordnode.Raised l' (Ordnode.dual r).size∧Ordnode.BalancedSz l' (Ordnode.dual l).size)∨
  ∃ r',Ordnode.Raised (Ordnode.dual l).size r'∧Ordnode.BalancedSz (Ordnode.dual r).size r' := by
  rw [sizeDualCF,sizeDualCF]
  rcases h with ⟨a,hr,hb⟩|⟨a,hr,hb⟩
  · exact Or.inr ⟨a,hr,balancedSymPA c hb⟩
  · exact Or.inl ⟨a,hr,balancedSymPA c hb⟩

theorem dualEraseMinPA (c:Cert) {α:Type u} (t:Ordnode α) : Ordnode.dual (Ordnode.eraseMin t)=Ordnode.eraseMax (Ordnode.dual t) := by
  induction t with
  | nil=>rfl
  | node s l x r ihl _=>
    cases l with
    | nil=>rfl
    | node ls ll y lr=>
      change Ordnode.dual (Ordnode.balanceR (Ordnode.eraseMin (Ordnode.node ls ll y lr)) x r)=Ordnode.balanceL (Ordnode.dual r) x (Ordnode.eraseMax (Ordnode.dual (Ordnode.node ls ll y lr)))
      rw [dualBalanceRPA c,ihl]

theorem dualEraseMaxPA (c:Cert) {α:Type u} (t:Ordnode α) : Ordnode.dual (Ordnode.eraseMax t)=Ordnode.eraseMin (Ordnode.dual t) := by
  have e:=dualEraseMinPA c (Ordnode.dual t)
  rw [dualTwiceCF] at e
  exact (congrArg Ordnode.dual e).symm.trans (dualTwiceCF _)
end Peanlib.OrdnodePA
