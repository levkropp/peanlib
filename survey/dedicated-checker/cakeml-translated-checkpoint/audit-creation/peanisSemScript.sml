Theory peanisSem
Ancestors
  peanisPa arithmetic list
Libs
  bossLib

Definition push_def:
  push a r i = if i = 0 then a else r (i - 1)
End
Definition teval_def:
  (teval (PVar i) r = r i) /\
  (teval PZero r = 0) /\
  (teval (PSucc a) r = SUC (teval a r)) /\
  (teval (PAdd a b) r = teval a r + teval b r) /\
  (teval (PMul a b) r = teval a r * teval b r)
End
Definition holds_def:
  (holds PBot r w = F) /\
  (holds (PEq a b) r w = (teval a r = teval b r)) /\
  (holds (PMem a i) r w = w i (teval a r)) /\
  (holds (PImp a b) r w = (holds a r w ==> holds b r w)) /\
  (holds (PAllN p) r w = (!a. holds p (push a r) w)) /\
  (holds (PAllS p) r w = (!a:num->bool. holds p r (push a w)))
End

Theorem teval_sub:
  !t s r. teval (ts t s) r = teval t (\i. teval (s i) r)
Proof
  Induct >> simp [ts_def,teval_def]
QED
Theorem push_SUC[simp]:
  !a r i. push a r (SUC i) = r i
Proof
  simp [push_def]
QED
Theorem push_zero[simp]:
  !a r. push a r 0 = a
Proof
  simp [push_def]
QED
Theorem tup_eval:
  !t a r. teval (tup t) (push a r) = teval t r
Proof
  simp [tup_def,teval_sub,teval_def,ETA_AX]
QED
Theorem liftN_eval:
  !s a r. (\i. teval (liftN s i) (push a r)) =
           push a (\i. teval (s i) r)
Proof
  simp [FUN_EQ_THM,liftN_def,push_def,teval_def] >>
  rw [] >> simp [tup_eval,teval_def,push_def]
QED
Theorem liftS_eval:
  !s a w. (\i. push a w (liftS s i)) = push a (\i. w (s i))
Proof
  simp [FUN_EQ_THM,liftS_def] >> rpt gen_tac >> Cases_on `i` >> simp []
QED

Theorem holds_sub:
  !p n s r w.
    holds (fs p n s) r w = holds p (\i. teval (n i) r) (\i. w (s i))
Proof
  Induct >> simp [fs_def,holds_def,teval_sub,liftN_eval,liftS_eval]
QED

Theorem upN_holds:
  !p a r w. holds (upN p) (push a r) w = holds p r w
Proof
  simp [upN_def,holds_sub,teval_def,ETA_AX]
QED

Theorem atN_holds:
  !p t r w. holds (atN p t) r w = holds p (push (teval t r) r) w
Proof
  rw [atN_def,holds_sub,ETA_AX] >>
  AP_THM_TAC >> AP_TERM_TAC >>
  simp [FUN_EQ_THM,push_def] >> rw [] >> simp [teval_def]
QED

Theorem step_holds:
  !p a r w. holds (step p) (push a r) w = holds p (push (SUC a) r) w
Proof
  rw [step_def,holds_sub,ETA_AX] >>
  AP_THM_TAC >> AP_TERM_TAC >>
  simp [FUN_EQ_THM,push_def] >> Cases_on `i` >> simp [teval_def]
QED

Theorem law_valid:
  !l r w. holds (claim l) r w
Proof
  Cases >> simp [claim_def,holds_def,teval_def,neg_def,ADD_CLAUSES,MULT_CLAUSES]
QED

Theorem induction_valid:
  !p r w. holds (inductionAx p) r w
Proof
  rw [inductionAx_def,holds_def,atN_holds,teval_def,step_holds] >>
  Induct_on `a` >> simp []
QED

Theorem derives_valid:
  !g p. pa_derives g p ==>
    !r w. EVERY (\q. holds q r w) g ==> holds p r w
Proof
  ho_match_mp_tac pa_derives_ind >> rw [holds_def,neg_def]
  >- fs [EVERY_MEM]
  >- simp [law_valid]
  >- (first_x_assum irule >> fs [EVERY_MAP,EVERY_MEM,upN_holds])
  >- fs [atN_holds]
  >- (qpat_x_assum `!r w. _ ==> teval a r = teval b r` (qspecl_then [`r`,`w`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> fs [atN_holds] >>
      qpat_x_assum `!r w. _ ==> holds p _ w` (qspecl_then [`r`,`w`] mp_tac) >> fs[])
  >- simp [induction_valid]
QED

Theorem accepted_nat_valid:
  !p d. accept p d ==> !r w. holds p r w
Proof
  rpt strip_tac >> drule accept_sound >> strip_tac >> drule derives_valid >> simp []
QED

fun audit_created (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
 print ("CREATION AUDIT "^name^" tags=["^String.concatWith "," oracles^"] axioms=["^String.concatWith "," axioms^"]\n");
 if List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected theorem oracle/axiom" end;
val _ = List.app audit_created [("derives_valid",derives_valid),("accepted_nat_valid",accepted_nat_valid)];
