Theory peanisPa
Ancestors
  arithmetic list
Libs
  bossLib

Datatype:
  pterm = PVar num | PZero | PSucc pterm | PAdd pterm pterm | PMul pterm pterm
End

Datatype:
  pform = PBot | PEq pterm pterm | PMem pterm num | PImp pform pform
        | PAllN pform | PAllS pform
End

Datatype:
  plaw = PRefl pterm | PInjective pterm pterm | PNonzero pterm
       | PAddZero pterm | PAddSucc pterm pterm
       | PMulZero pterm | PMulSucc pterm pterm
End

Datatype:
  pcert = PHole | PHyp | PLaw plaw | PIntro pcert
        | PApp pform pcert pcert | PDne pcert | PGenN pcert | PGenS pcert
        | PSpecN pform pterm pcert | PSpecS pform num pcert
        | PSubst pform pterm pterm pcert pcert | PInd pform | PComp pform
End

Definition ts_def:
  (ts (PVar i) s = s i) /\
  (ts PZero s = PZero) /\
  (ts (PSucc a) s = PSucc (ts a s)) /\
  (ts (PAdd a b) s = PAdd (ts a s) (ts b s)) /\
  (ts (PMul a b) s = PMul (ts a s) (ts b s))
End
Definition tup_def:
  tup t = ts t (\i. PVar (SUC i))
End
Definition liftN_def:
  liftN s i = if i = 0 then PVar 0 else tup (s (i - 1))
End
Definition liftS_def:
  liftS s i = if i = 0 then 0 else SUC (s (i - 1))
End
Definition fs_def:
  (fs PBot n s = PBot) /\
  (fs (PEq a b) n s = PEq (ts a n) (ts b n)) /\
  (fs (PMem a i) n s = PMem (ts a n) (s i)) /\
  (fs (PImp a b) n s = PImp (fs a n s) (fs b n s)) /\
  (fs (PAllN p) n s = PAllN (fs p (liftN n) s)) /\
  (fs (PAllS p) n s = PAllS (fs p n (liftS s)))
End
Definition atN_def:
  atN p t = fs p (\i. if i = 0 then t else PVar (i - 1)) (\i. i)
End
Definition upN_def:
  upN p = fs p (\i. PVar (SUC i)) (\i. i)
End
Definition step_def:
  step p = fs p (\i. if i = 0 then PSucc (PVar 0) else PVar i) (\i. i)
End
Definition neg_def:
  neg p = PImp p PBot
End
Definition first_def:
  (first PBot = T) /\
  (first (PEq a b) = T) /\
  (first (PMem a i) = F) /\
  (first (PImp a b) = (first a /\ first b)) /\
  (first (PAllN a) = first a) /\
  (first (PAllS a) = F)
End
Definition arith_def:
  (arith PBot = T) /\
  (arith (PEq a b) = T) /\
  (arith (PMem a i) = T) /\
  (arith (PImp a b) = (arith a /\ arith b)) /\
  (arith (PAllN a) = arith a) /\
  (arith (PAllS a) = F)
End
Definition tscoped_def:
  (tscoped (PVar i) n = (i < n)) /\
  (tscoped PZero n = T) /\
  (tscoped (PSucc a) n = tscoped a n) /\
  (tscoped (PAdd a b) n = (tscoped a n /\ tscoped b n)) /\
  (tscoped (PMul a b) n = (tscoped a n /\ tscoped b n))
End
Definition fscoped_def:
  (fscoped PBot n s = T) /\
  (fscoped (PEq a b) n s = (tscoped a n /\ tscoped b n)) /\
  (fscoped (PMem a i) n s = (tscoped a n /\ i < s)) /\
  (fscoped (PImp a b) n s = (fscoped a n s /\ fscoped b n s)) /\
  (fscoped (PAllN p) n s = fscoped p (SUC n) s) /\
  (fscoped (PAllS p) n s = fscoped p n (SUC s))
End
Definition claim_def:
  (claim (PRefl a) = PEq a a) /\
  (claim (PInjective a b) = PImp (PEq (PSucc a) (PSucc b)) (PEq a b)) /\
  (claim (PNonzero a) = neg (PEq (PSucc a) PZero)) /\
  (claim (PAddZero a) = PEq (PAdd a PZero) a) /\
  (claim (PAddSucc a b) = PEq (PAdd a (PSucc b)) (PSucc (PAdd a b))) /\
  (claim (PMulZero a) = PEq (PMul a PZero) PZero) /\
  (claim (PMulSucc a b) = PEq (PMul a (PSucc b)) (PAdd (PMul a b) a))
End
Definition inductionAx_def:
  inductionAx p = PImp (atN p PZero) (PImp (PAllN (PImp p (step p))) (PAllN p))
End

Inductive pa_derives:
  (!g p. MEM p g ==> pa_derives g p) /\
  (!g l. pa_derives g (claim l)) /\
  (!g a b. first a /\ pa_derives (a::g) b ==> pa_derives g (PImp a b)) /\
  (!g a b. first a /\ pa_derives g (PImp a b) /\ pa_derives g a ==> pa_derives g b) /\
  (!g p. pa_derives g (neg (neg p)) ==> pa_derives g p) /\
  (!g p. pa_derives (MAP upN g) p ==> pa_derives g (PAllN p)) /\
  (!g p t. first p /\ pa_derives g (PAllN p) ==> pa_derives g (atN p t)) /\
  (!g p a b. first p /\ pa_derives g (PEq a b) /\ pa_derives g (atN p a) ==>
      pa_derives g (atN p b)) /\
  (!g p. first p /\ arith p ==> pa_derives g (inductionAx p))
End

Definition check_def:
  (check PHole g goal = F) /\
  (check PHyp g goal = MEM goal g) /\
  (check (PLaw l) g goal = (goal = claim l)) /\
  (check (PIntro d) g goal = (case goal of PImp a b => first a /\ check d (a::g) b | _ => F)) /\
  (check (PApp a f x) g goal = (first a /\ check f g (PImp a goal) /\ check x g a)) /\
  (check (PDne d) g goal = check d g (neg (neg goal))) /\
  (check (PGenN d) g goal = (case goal of PAllN p => check d (MAP upN g) p | _ => F)) /\
  (check (PGenS d) g goal = F) /\
  (check (PSpecN p t d) g goal = (first p /\ goal = atN p t /\ check d g (PAllN p))) /\
  (check (PSpecS p i d) g goal = F) /\
  (check (PSubst p a b e d) g goal = (first p /\ goal = atN p b /\ check e g (PEq a b) /\ check d g (atN p a))) /\
  (check (PInd p) g goal = (first p /\ arith p /\ goal = inductionAx p)) /\
  (check (PComp p) g goal = F)
End
Definition accept_def:
  accept goal d <=> fscoped goal 0 0 /\ first goal /\ check d [] goal
End

Theorem check_sound:
  !d g goal. check d g goal ==> pa_derives g goal
Proof
  Induct >> rw [check_def,AllCaseEqs()]
  >- metis_tac [el 1 (CONJUNCTS pa_derives_rules)]
  >- metis_tac [el 2 (CONJUNCTS pa_derives_rules)]
  >- (Cases_on `goal` >> fs [] >> metis_tac [el 3 (CONJUNCTS pa_derives_rules)])
  >- metis_tac [el 4 (CONJUNCTS pa_derives_rules)]
  >- metis_tac [el 5 (CONJUNCTS pa_derives_rules)]
  >- (Cases_on `goal` >> fs [] >> metis_tac [el 6 (CONJUNCTS pa_derives_rules)])
  >- metis_tac [el 7 (CONJUNCTS pa_derives_rules)]
  >- metis_tac [el 8 (CONJUNCTS pa_derives_rules)]
  >- metis_tac [el 9 (CONJUNCTS pa_derives_rules)]
QED
Theorem accept_sound:
  !goal d. accept goal d ==> fscoped goal 0 0 /\ first goal /\ pa_derives [] goal
Proof
  simp [accept_def] >> metis_tac [check_sound]
QED
Theorem accept_refl:
  accept (PEq PZero PZero) (PLaw (PRefl PZero))
Proof
  simp [accept_def,check_def,claim_def,fscoped_def,first_def,tscoped_def]
QED
Theorem reject_hole:
  !goal. ~accept goal PHole
Proof
  simp [accept_def,check_def]
QED

fun audit_created (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
 print ("CREATION AUDIT "^name^" tags=["^String.concatWith "," oracles^"] axioms=["^String.concatWith "," axioms^"]\n");
 if List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected theorem oracle/axiom" end;
val _ = List.app audit_created [("check_sound",check_sound),("accept_sound",accept_sound)];
