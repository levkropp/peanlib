Theory peanisRecord
Ancestors
  peanisFast peanisTarget peanisLexProof list
Libs
  bossLib

Definition accept_header_def:
  accept_header = [65;67;67;69;80;84;45;80;65;45;49;32;99;53;53;98;101;55;57;53;53;54;51;97;52;53;55;55;52;57;53;102;99;55;98;100;97;55;54;57;50;53;54;57;99;100;99;56;48;102;97;49;57;98;101;98;57;101;50;50;102;56;99;57;52;54;55;57;101;101;101;53;50;52;49;51;10]
End
Definition accept_footer_def:
  accept_footer = [69;78;68;45;80;65;45;65;67;67;69;80;84;45;49;10]
End
Definition reject_record_def:
  reject_record = [82;69;74;69;67;84;45;80;65;45;49;10]
End
Definition acceptance_record_def:
  acceptance_record bytes = accept_header ++ bytes ++ accept_footer
End
Definition verifier_record_def:
  verifier_record bytes =
    if verify_fast_against authorized_formula bytes then acceptance_record bytes
    else reject_record
End
Definition host_accept_def:
  host_accept terminated_success actual_stdout supplied_bytes <=>
    terminated_success /\ actual_stdout = acceptance_record supplied_bytes
End

Theorem reject_never_accept:
  !bytes. reject_record <> acceptance_record bytes
Proof
  simp [reject_record_def,acceptance_record_def,accept_header_def]
QED
Theorem host_resource_failure:
  !out bytes. ~host_accept F out bytes
Proof
  simp [host_accept_def]
QED
Theorem host_exact_record:
  !ok out supplied. host_accept ok out supplied ==>
    ok /\ out = accept_header ++ supplied ++ accept_footer
Proof
  simp [host_accept_def,acceptance_record_def]
QED
Theorem host_positive_sound:
  !bytes. host_accept T (verifier_record bytes) bytes ==>
    ?nodes ti pi d. parse_stream bytes = SOME (nodes,ti,pi) /\
      select nodes ti pi = SOME (authorized_formula,d) /\
      fscoped authorized_formula 0 0 /\ first authorized_formula /\
      pa_derives [] authorized_formula /\ !r w. holds authorized_formula r w
Proof
  rpt strip_tac >> fs [host_accept_def,verifier_record_def] >>
  Cases_on `verify_fast_against authorized_formula bytes` >> fs [reject_never_accept] >>
  drule verify_fast_sound >> simp []
QED
