namespace Peanlib.OrdnodePA
open Ordnode
universe u

theorem balanceLEqPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (sl:l.Sized) (sr:r.Sized)
  (H1:l.size=0 → r.size≤1) (H2:1≤l.size → 1≤r.size → r.size≤Ordnode.delta*l.size) : Ordnode.balanceL l x r=Ordnode.balance l x r := by
  cases r with
  | nil=>rfl
  | node rs rl rx rr=>
    cases l with
    | nil=>
      obtain ⟨e,el,er⟩:=smallNodeFieldsPA c sr (H1 rfl)
      subst rs;subst rl;subst rr;rfl
    | node ls ll lx lr=>
      have no:¬Ordnode.delta*ls<rs:=Nat.not_lt_of_ge (H2 (sizedPosPA (optBase c) sl) (sizedPosPA (optBase c) sr))
      unfold Ordnode.balanceL Ordnode.balance;dsimp only [id]
      rw [if_neg no]
      by_cases h:Ordnode.delta*rs<ls
      · rw [if_pos h,if_pos h]
        cases ll with
        | nil=>rfl
        | node lls lll llx llr=>
          cases lr with
          | nil=>rfl
          | node lrs lrl lrx lrr=>
            change (if lrs<Ordnode.ratio*lls then Ordnode.node (ls+rs+1) (Ordnode.node lls lll llx llr) lx (Ordnode.node (rs+lrs+1) (Ordnode.node lrs lrl lrx lrr) x (Ordnode.node rs rl rx rr)) else
               Ordnode.node (ls+rs+1) (Ordnode.node (lls+lrl.size+1) (Ordnode.node lls lll llx llr) lx lrl) lrx (Ordnode.node (lrr.size+rs+1) lrr x (Ordnode.node rs rl rx rr))) =
              (if lrs<Ordnode.ratio*lls then Ordnode.node (ls+rs+1) (Ordnode.node lls lll llx llr) lx (Ordnode.node (lrs+rs+1) (Ordnode.node lrs lrl lrx lrr) x (Ordnode.node rs rl rx rr)) else
               Ordnode.node (ls+rs+1) (Ordnode.node (lls+lrl.size+1) (Ordnode.node lls lll llx llr) lx lrl) lrx (Ordnode.node (lrr.size+rs+1) lrr x (Ordnode.node rs rl rx rr)))
            split_ifs
            · rw [sumComm (optBase c) rs lrs]
            · rfl
      · rw [if_neg h,if_neg h]

theorem raisedLeCF {n m:Nat} (h:Ordnode.Raised n m) : n≤m := h.elim (fun e=>e.symm ▸ Nat.le_refl n) (fun e=>e.symm ▸ Nat.le_succ n)

theorem balanceLeftPrimePA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized)
  (H:(∃ l',Ordnode.Raised l' l.size∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r.size r'∧Ordnode.BalancedSz l.size r') : Ordnode.balanceL l x r=Ordnode.balance' l x r := by
  apply Eq.trans _ (balanceFullPA c l x r hl hr sl sr)
  apply balanceLEqPA c l x r sl sr
  · intro l0
    rcases H with ⟨a,e,hb⟩|⟨b,e,hb⟩
    · have az:a=0:=Nat.eq_zero_of_le_zero (l0 ▸ raisedLeCF e)
      have hz:Ordnode.BalancedSz 0 r.size:=az ▸ hb
      exact (balancedZeroPA (optBase c) r.size).mp (balancedSymPA (optBase c) hz)
    · have hb':Ordnode.BalancedSz 0 b:=l0 ▸ hb
      exact Nat.le_trans (raisedLeCF e) ((balancedZeroPA (optBase c) b).mp (balancedSymPA (optBase c) hb'))
  · intro lp _
    have p:1≤Ordnode.delta*l.size:=Nat.le_trans (by decide : 1≤3) (Nat.mul_le_mul_left 3 lp)
    rcases H with ⟨a,e,hb⟩|⟨b,e,hb⟩
    · rcases hb with small|hbal
      · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) small) p
      · exact Nat.le_trans hbal.2 (Nat.mul_le_mul_left _ (raisedLeCF e))
    · rcases hb with small|hbal
      · exact Nat.le_trans (raisedLeCF e) (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) small) p)
      · exact Nat.le_trans (raisedLeCF e) hbal.2

theorem balanceRightPrimePA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized)
  (H:(∃ l',Ordnode.Raised l.size l'∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r' r.size∧Ordnode.BalancedSz l.size r') : Ordnode.balanceR l x r=Ordnode.balance' l x r := by
  have e:=balanceLeftPrimePA c (Ordnode.dual r) x (Ordnode.dual l) (balancedDualPA (optBase c) r hr) (balancedDualPA (optBase c) l hl)
    (sizedDualPA (optBase c) r sr) (sizedDualPA (optBase c) l sl) (balanceSzDualPA (optBase c) H)
  have d:Ordnode.dual (Ordnode.balanceR l x r)=Ordnode.dual (Ordnode.balance' l x r):=
    (dualBalanceRPA (optBase c) l x r).trans (e.trans (dualBalancePA (optBase c) l x r).symm)
  exact (dualTwiceCF _).symm.trans ((congrArg Ordnode.dual d).trans (dualTwiceCF _))

theorem sizeBalanceLeftPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized)
  (H:(∃ l',Ordnode.Raised l' l.size∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r.size r'∧Ordnode.BalancedSz l.size r') : (Ordnode.balanceL l x r).size=l.size+r.size+1 :=
  (congrArg Ordnode.size (balanceLeftPrimePA c l x r hl hr sl sr H)).trans (sizeBalancePA (optBase c) sl sr)

theorem sizeBalanceRightPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized)
  (H:(∃ l',Ordnode.Raised l.size l'∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r' r.size∧Ordnode.BalancedSz l.size r') : (Ordnode.balanceR l x r).size=l.size+r.size+1 :=
  (congrArg Ordnode.size (balanceRightPrimePA c l x r hl hr sl sr H)).trans (sizeBalancePA (optBase c) sl sr)
end Peanlib.OrdnodePA
