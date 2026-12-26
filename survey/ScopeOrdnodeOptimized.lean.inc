namespace Peanlib.OrdnodePA
open Ordnode
universe u

set_option linter.unusedSimpArgs false in
theorem dualBalanceLPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.balanceL l x r)=Ordnode.balanceR (Ordnode.dual r) x (Ordnode.dual l) := by
  unfold Ordnode.balanceL Ordnode.balanceR
  cases r with
  | nil=>
    cases l with
    | nil=>rfl
    | node ls ll lx lr=>
      cases ll <;> cases lr <;> dsimp only [Ordnode.dual,id] <;> try rfl
      split_ifs <;> simp (config := {failIfUnchanged := false}) only [sizeDualCF,Ordnode.dual,sumComm c,-eq_self] <;> rfl
  | node rs rl rx rr=>
    cases l with
    | nil=>rfl
    | node ls ll lx lr=>
      dsimp only [Ordnode.dual,id]
      split_ifs
      · cases ll <;> cases lr <;> try rfl
        dsimp only [Ordnode.dual,id]
        split_ifs <;> simp (config := {failIfUnchanged := false}) only [sizeDualCF,Ordnode.dual,sumComm c,-eq_self] <;> rfl
      · simp (config := {failIfUnchanged := false}) only [sizeDualCF,Ordnode.dual,sumComm c,-eq_self];rfl

theorem dualBalanceRPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.balanceR l x r)=Ordnode.balanceL (Ordnode.dual r) x (Ordnode.dual l) := by
  have e:=dualBalanceLPA c (Ordnode.dual r) x (Ordnode.dual l)
  rw [dualTwiceCF,dualTwiceCF] at e
  exact (congrArg Ordnode.dual e).symm.trans (dualTwiceCF _)
end Peanlib.OrdnodePA
