Theory peanisLexProof
Ancestors
  peanisTarget peanisBytes list arithmetic
Libs
  bossLib BasicProvers

Theorem parse_root_suffix:
  !ch inp i tail. parse_root ch inp = SOME (i,tail) ==>
    ?pre. inp = pre ++ [10] ++ tail
Proof
  rw [parse_root_def] >> EVERY_CASE_TAC >> fs [] >>
  drule line_exact >> metis_tac []
QED

Theorem parse_rows_suffix:
  !n inp nodes tail. parse_rows n inp = SOME (nodes,tail) ==>
    ?pre. inp = pre ++ tail
Proof
  Induct >> rw [parse_rows_def] >> EVERY_CASE_TAC >> fs [] >>
  drule line_exact >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  metis_tac [APPEND_ASSOC]
QED

Theorem parse_stream_final_lf:
  !inp nodes ti pi. parse_stream inp = SOME (nodes,ti,pi) ==>
    ?pre. inp = pre ++ [10]
Proof
  rw [parse_stream_def] >> EVERY_CASE_TAC >> fs [] >>
  drule line_exact >> strip_tac >>
  imp_res_tac parse_rows_suffix >>
  imp_res_tac parse_root_suffix >>
  metis_tac [APPEND_ASSOC,APPEND_NIL]
QED

Theorem verify_against_final_lf:
  !expected bytes. verify_against expected bytes ==> ?pre. bytes = pre ++ [10]
Proof
  rw [] >> drule against_sound >> strip_tac >>
  metis_tac [parse_stream_final_lf]
QED

Theorem digits_valid:
  !xs acc n. digits xs acc = SOME n ==>
    EVERY (\c. 48 <= c /\ c <= 57) xs /\
    n = FOLDL (\x c. 10*x + (c-48)) acc xs
Proof
  Induct >> rw [digits_def] >> fs [] >> metis_tac []
QED

Theorem decimal_canonical:
  !xs n. decimal xs = SOME n ==>
    xs <> [] /\ EVERY (\c. 48 <= c /\ c <= 57) xs /\
    (xs = [48] \/ HD xs <> 48) /\
    n = FOLDL (\x c. 10*x + (c-48)) 0 xs
Proof
  Cases >> rw [decimal_def] >>
  Cases_on `h = 48`
  >- (Cases_on `t` >> fs [decimal_def]) >>
  Cases_on `t` >> fs [decimal_def] >>
  imp_res_tac digits_valid >> fs []
QED

fun audit_created (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
 print ("CREATION AUDIT "^name^" tags=["^String.concatWith "," oracles^"] axioms=["^String.concatWith "," axioms^"]\n");
 if List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected theorem oracle/axiom" end;
val _ = List.app audit_created [("verify_against_final_lf",verify_against_final_lf),("decimal_canonical",decimal_canonical)];
