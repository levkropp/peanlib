Theory peanisFast
Ancestors
  peanisTarget peanisWire peanisBytes sptree list arithmetic
Libs
  bossLib

(* Verified persistent integer-map implementation of the constructor table.
   This preserves direct recursive PA check; it is NOT the prior slow proof
   judgment trace reconstruction. *)
Definition table_rel_def:
  table_rel vals table <=>
    !i. lookup i table = if i < LENGTH vals then SOME (EL i vals) else NONE
End
Definition get_fast_def:
  get_fast table i = case lookup i table of NONE=>NONE | SOME v=>v
End
Definition row_fast_def:
  (row_fast t (LitN n) = SOME (VNat n)) /\
  (row_fast t (ConstTag k) = mkconst k) /\
  (row_fast t (ApplyNode f a) = apply (get_fast t f) (get_fast t a))
End
Definition decode_fast_def:
  (decode_fast [] n t = SOME (n,t)) /\
  (decode_fast (r::rs) n t =
    if prior n r then decode_fast rs (SUC n) (insert n (row_fast t r) t) else NONE)
End
Definition select_fast_def:
  select_fast nodes ti pi =
    case decode_fast nodes 0 LN of NONE=>NONE | SOME (n,t) =>
      case (get_fast t ti,get_fast t pi) of
          (SOME (VForm p),SOME (VProof d))=>SOME (p,d)
        | _=>NONE
End
Definition verify_fast_against_def:
  verify_fast_against expected bytes =
    case parse_stream bytes of NONE=>F | SOME (nodes,ti,pi)=>
      case select_fast nodes ti pi of NONE=>F | SOME (p,d)=>(p=expected /\ accept p d)
End

Theorem empty_table_rel:
  table_rel [] LN
Proof
  simp [table_rel_def]
QED
Theorem get_fast_eq:
  !vals t i. table_rel vals t ==> get_fast t i = fetch vals i
Proof
  rw [table_rel_def,get_fast_def,fetch_def]
QED
Theorem insert_table_rel:
  !vals t v. table_rel vals t ==> table_rel (SNOC v vals) (insert (LENGTH vals) v t)
Proof
  rw[table_rel_def,lookup_insert] >> Cases_on `i = LENGTH vals` >> fs [EL_SNOC,EL_LENGTH_SNOC] >> Cases_on `i < LENGTH vals` >> fs [EL_SNOC,EL_LENGTH_SNOC] >> (TRY (COND_CASES_TAC >> fs [EL_SNOC,EL_LENGTH_SNOC])) >> decide_tac
QED
Theorem row_fast_eq:
  !vals t r. table_rel vals t ==> row_fast t r = row vals r
Proof
  rpt strip_tac >> drule get_fast_eq >> strip_tac >> Cases_on `r` >> simp [row_fast_def,row_def]
QED
Theorem decode_fast_refines:
  !nodes vals t. table_rel vals t ==>
    case decode nodes vals of
      NONE => decode_fast nodes (LENGTH vals) t = NONE
    | SOME out => ?t'. decode_fast nodes (LENGTH vals) t = SOME (LENGTH out,t') /\ table_rel out t'
Proof
  Induct >> rw [decode_def,decode_fast_def]
  >> `table_rel (SNOC (row vals h) vals) (insert (LENGTH vals) (row_fast t h) t)`
       by (imp_res_tac row_fast_eq >> simp [insert_table_rel])
  >> first_x_assum drule >> simp [LENGTH_SNOC] >> metis_tac []
QED
Theorem select_fast_exact:
  !nodes ti pi. select_fast nodes ti pi = select nodes ti pi
Proof
  rw [select_fast_def,select_def]
  >> qspecl_then [`nodes`,`[]`,`LN`] mp_tac decode_fast_refines
  >> simp [empty_table_rel]
  >> CASE_TAC >> rw [] >> drule get_fast_eq >> strip_tac >> simp []
QED
Theorem verify_fast_exact:
  !expected bytes. verify_fast_against expected bytes = verify_against expected bytes
Proof
  simp [verify_fast_against_def,verify_against_def,select_fast_exact]
QED
Theorem verify_fast_sound:
  !expected bytes. verify_fast_against expected bytes ==>
    ?nodes ti pi d. parse_stream bytes = SOME (nodes,ti,pi) /\
      select nodes ti pi = SOME (expected,d) /\ fscoped expected 0 0 /\
      first expected /\ pa_derives [] expected /\ !r w. holds expected r w
Proof
  simp [verify_fast_exact] >> metis_tac [against_sound]
QED

fun audit_created (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
 print ("CREATION AUDIT "^name^" tags=["^String.concatWith "," oracles^"] axioms=["^String.concatWith "," axioms^"]\n");
 if List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected theorem oracle/axiom" end;
val _ = List.app audit_created [("decode_fast_refines",decode_fast_refines),("select_fast_exact",select_fast_exact),("verify_fast_exact",verify_fast_exact),("verify_fast_sound",verify_fast_sound)];
