from pathlib import Path
import hashlib,json,subprocess
r=Path(__file__).parent
authority='c55be795563a4577495fc7bda7692569cdc80fa19beb9e22f8c94679eee52413'
header=('ACCEPT-PA-1 '+authority+'\n').encode();footer=b'END-PA-ACCEPT-1\n';reject=b'REJECT-PA-1\n'
s=(r/'checker-bound.cml').read_text()
s=s.replace('val result=(run (String.explode (TextIO.inputAll input)) handle Bad=>False);','val input_text=TextIO.inputAll input;\nval result=(run (String.explode input_text) handle Bad=>False);')
s=s.replace('val _=TextIO.print (if result then "ACCEPT\\n" else "REJECT\\n");','val _=if result then (TextIO.print "'+header.decode().replace('\n','\\n')+'";TextIO.print input_text;TextIO.print "'+footer.decode().replace('\n','\\n')+'") else TextIO.print "'+reject.decode().replace('\n','\\n')+'";')
assert 'TextIO.print input_text' in s
(r/'checker-record.cml').write_text(s)
def hol_list(b):return '['+';'.join(map(str,b))+']'
model='''Theory peanisRecord
Ancestors
  peanisFast peanisTarget peanisLexProof list
Libs
  bossLib

Definition accept_header_def:
  accept_header = '''+hol_list(header)+'''
End
Definition accept_footer_def:
  accept_footer = '''+hol_list(footer)+'''
End
Definition reject_record_def:
  reject_record = '''+hol_list(reject)+'''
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
    terminated_success /\\ actual_stdout = acceptance_record supplied_bytes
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
    ok /\\ out = accept_header ++ supplied ++ accept_footer
Proof
  simp [host_accept_def,acceptance_record_def]
QED
Theorem host_positive_sound:
  !bytes. host_accept T (verifier_record bytes) bytes ==>
    ?nodes ti pi d. parse_stream bytes = SOME (nodes,ti,pi) /\\
      select nodes ti pi = SOME (authorized_formula,d) /\\
      fscoped authorized_formula 0 0 /\\ first authorized_formula /\\
      pa_derives [] authorized_formula /\\ !r w. holds authorized_formula r w
Proof
  rpt strip_tac >> fs [host_accept_def,verifier_record_def] >>
  Cases_on `verify_fast_against authorized_formula bytes` >> fs [reject_never_accept] >>
  drule verify_fast_sound >> simp []
QED
'''
(r/'hol-model-release/peanisRecordScript.sml').write_text(model)
(r/'record-spec.json').write_text(json.dumps({'authority_source_sha':authority,'header':header.decode(),'footer':footer.decode(),'reject':reject.decode(),'require_exit_status':0,'exact_stdout':'header + full original input bytes + footer'},indent=2)+'\n')
