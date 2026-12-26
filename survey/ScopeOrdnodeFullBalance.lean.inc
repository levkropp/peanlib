namespace Peanlib.OrdnodePA
open Ordnode
universe u

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
theorem balanceNilLeftPA (c:OptCert) {α:Type u} (x:α) (r:Ordnode α) (hr:r.Balanced) (sr:r.Sized) :
    Ordnode.balance Ordnode.nil x r=Ordnode.balance' Ordnode.nil x r := by
  cases r with
  | nil=>rfl
  | node rs rl y rr=>
    cases rl with
    | nil=>
      cases rr with
      | nil=>
        have e:rs=1:=sr.1;subst rs;rfl
      | node rrs rrl z rrr=>
        have hb:rrs≤1:=(balancedZeroPA (optBase c) rrs).mp (balancedSymPA (optBase c) hr.1)
        obtain ⟨e,el,er⟩:=smallNodeFieldsPA c sr.2.2 hb
        subst rrs;subst rrl;subst rrr
        have eq:rs=2:=sr.1;subst rs;rfl
    | node rls rll z rlr=>
      cases rr with
      | nil=>
        have hb:rls≤1:=(balancedZeroPA (optBase c) rls).mp hr.1
        obtain ⟨e,el,er⟩:=smallNodeFieldsPA c sr.2.1 hb
        subst rls;subst rll;subst rlr
        have eq:rs=2:=sr.1;subst rs;rfl
      | node rrs rrl w rrr=>
        let rl:Ordnode α:=Ordnode.node rls rll z rlr
        let rr:Ordnode α:=Ordnode.node rrs rrl w rrr
        let r:Ordnode α:=Ordnode.node rs rl y rr
        have large:1<rs:=sr.1.symm ▸ parentPositive c rls rrs (sizedPosPA (optBase c) sr.2.1) (sizedPosPA (optBase c) sr.2.2)
        have notSmall:¬(Ordnode.nil:Ordnode α).size+r.size≤1:=by
          intro h;change 0+rs≤1 at h;rw [zeroAddPA c rs] at h;exact Nat.not_le_of_gt large h
        have heavy:Ordnode.delta*(Ordnode.nil:Ordnode α).size<r.size:=sizedPosPA (optBase c) sr
        rw [chooseBalanceLPA c Ordnode.nil x r notSmall heavy]
        have rt: (Ordnode.rotateL Ordnode.nil x r).size=rs+1:=by
          have h:=rotateLSizePA (optBase c) (l:=Ordnode.nil) (x:=x) sr
          change (Ordnode.rotateL Ordnode.nil x r).size=0+rs+1 at h
          rw [zeroAddPA c rs] at h;exact h
        apply Eq.trans _ (restoreRootCF _ _ rt)
        change (if rls<Ordnode.ratio*rrs then Ordnode.node (rs+1) (Ordnode.node (rls+1) Ordnode.nil x rl) y rr else
          Ordnode.node (rs+1) (Ordnode.node (rll.size+1) Ordnode.nil x rll) z (Ordnode.node (rlr.size+rrs+1) rlr y rr)) =
          replaceRootCF (rs+1) (if rls<Ordnode.ratio*rrs then Ordnode.node3L Ordnode.nil x rl y rr else Ordnode.node4L Ordnode.nil x rl y rr)
        split_ifs
        · change Ordnode.node (rs+1) (Ordnode.node (rls+1) Ordnode.nil x rl) y rr =Ordnode.node (rs+1) (Ordnode.node (0+rls+1) Ordnode.nil x rl) y rr
          rw [zeroAddPA c]
        · change Ordnode.node (rs+1) (Ordnode.node (rll.size+1) Ordnode.nil x rll) z (Ordnode.node (rlr.size+rrs+1) rlr y rr)=
            Ordnode.node (rs+1) (Ordnode.node (0+rll.size+1) Ordnode.nil x rll) z (Ordnode.node (rlr.size+rrs+1) rlr y rr)
          rw [zeroAddPA c]

theorem balanceNilRightPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (hl:l.Balanced) (sl:l.Sized) :
    Ordnode.balance l x Ordnode.nil=Ordnode.balance' l x Ordnode.nil := by
  have e₁:Ordnode.balance l x Ordnode.nil=Ordnode.balanceL l x Ordnode.nil:=rfl
  have e₂aux:∀ t:Ordnode α,Ordnode.balanceR Ordnode.nil x t=Ordnode.balance Ordnode.nil x t:=by
    intro t;cases t with
    | nil=>rfl
    | node sz tl y tr=>cases tl <;> cases tr <;> rfl
  have e₂:=e₂aux (Ordnode.dual l)
  have e:Ordnode.dual (Ordnode.balance l x Ordnode.nil)=Ordnode.balance' Ordnode.nil x (Ordnode.dual l):=
    (congrArg Ordnode.dual e₁).trans ((dualBalanceLPA (optBase c) l x Ordnode.nil).trans (e₂.trans (balanceNilLeftPA c x (Ordnode.dual l) (balancedDualPA (optBase c) l hl) (sizedDualPA (optBase c) l sl))))
  have z:Ordnode.dual (Ordnode.balance l x Ordnode.nil)=Ordnode.dual (Ordnode.balance' l x Ordnode.nil):=
    e.trans (dualBalancePA (optBase c) l x Ordnode.nil).symm
  exact (dualTwiceCF _).symm.trans ((congrArg Ordnode.dual z).trans (dualTwiceCF _))

theorem balanceFullPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized) :
    Ordnode.balance l x r=Ordnode.balance' l x r := by
  cases l with
  | nil=>exact balanceNilLeftPA c x r hr sr
  | node ls ll lx lr=>
    cases r with
    | nil=>exact balanceNilRightPA c (Ordnode.node ls ll lx lr) x hl sl
    | node rs rl rx rr=>
      let l:Ordnode α:=Ordnode.node ls ll lx lr
      let r:Ordnode α:=Ordnode.node rs rl rx rr
      have lp:0<ls:=sizedPosPA (optBase c) sl
      have rp:0<rs:=sizedPosPA (optBase c) sr
      have small:¬l.size+r.size≤1:=Nat.not_le_of_gt (bothPositive c ls rs lp rp)
      by_cases hR:Ordnode.delta*ls<rs
      · rw [chooseBalanceLPA c l x r small hR]
        cases rl with
        | nil=>
          have hb:rr.size≤1:=(balancedZeroPA (optBase c) rr.size).mp (balancedSymPA (optBase c) hr.1)
          change 3*ls<rs at hR
          rw [sr.1] at hR
          change 3*ls<0+rr.size+1 at hR
          rw [zeroAddPA c] at hR
          exact False.elim (heavyBad c ls rr.size lp hb hR)
        | node rls rll rlx rlr=>
          cases rr with
          | nil=>
            have hb:rls≤1:=(balancedZeroPA (optBase c) rls).mp hr.1
            change 3*ls<rs at hR;rw [sr.1] at hR
            exact False.elim (heavyBad c ls rls lp hb hR)
          | node rrs rrl rrx rrr=>
            have rt:(Ordnode.rotateL l x r).size=ls+rs+1:=rotateLSizePA (optBase c) sr
            apply Eq.trans _ (restoreRootCF _ _ rt)
            change Ordnode.balance l x r=replaceRootCF (ls+rs+1) (Ordnode.rotateL l x r)
            unfold l r Ordnode.balance;dsimp only [id]
            rw [if_pos hR]
            change _=replaceRootCF (ls+rs+1) (if rls<Ordnode.ratio*rrs then
              Ordnode.node3L (Ordnode.node ls ll lx lr) x (Ordnode.node rls rll rlx rlr) rx (Ordnode.node rrs rrl rrx rrr) else
              Ordnode.node4L (Ordnode.node ls ll lx lr) x (Ordnode.node rls rll rlx rlr) rx (Ordnode.node rrs rrl rrx rrr))
            split_ifs <;> rfl
      · by_cases hL:Ordnode.delta*rs<ls
        · rw [chooseBalanceRPA c l x r small hL]
          cases ll with
          | nil=>
            have hb:lr.size≤1:=(balancedZeroPA (optBase c) lr.size).mp (balancedSymPA (optBase c) hl.1)
            change 3*rs<ls at hL;rw [sl.1] at hL
            change 3*rs<0+lr.size+1 at hL;rw [zeroAddPA c] at hL
            exact False.elim (heavyBad c rs lr.size rp hb hL)
          | node lls lll llx llr=>
            cases lr with
            | nil=>
              have hb:lls≤1:=(balancedZeroPA (optBase c) lls).mp hl.1
              change 3*rs<ls at hL;rw [sl.1] at hL
              exact False.elim (heavyBad c rs lls rp hb hL)
            | node lrs lrl lrx lrr=>
              have rt:(Ordnode.rotateR l x r).size=ls+rs+1:=rotateRSizePA (optBase c) sl
              apply Eq.trans _ (restoreRootCF _ _ rt)
              change Ordnode.balance l x r=replaceRootCF (ls+rs+1) (Ordnode.rotateR l x r)
              unfold l r Ordnode.balance;dsimp only [id]
              rw [if_neg hR,if_pos hL]
              change _=replaceRootCF (ls+rs+1) (if lrs<Ordnode.ratio*lls then
                Ordnode.node3R (Ordnode.node lls lll llx llr) lx (Ordnode.node lrs lrl lrx lrr) x (Ordnode.node rs rl rx rr) else
                Ordnode.node4R (Ordnode.node lls lll llx llr) lx (Ordnode.node lrs lrl lrx lrr) x (Ordnode.node rs rl rx rr))
              split_ifs <;> rfl
        · rw [chooseBalanceNonePA c l x r small hR hL]
          unfold l r Ordnode.balance;dsimp only [id]
          rw [if_neg hR,if_neg hL]
          rfl
end Peanlib.OrdnodePA
