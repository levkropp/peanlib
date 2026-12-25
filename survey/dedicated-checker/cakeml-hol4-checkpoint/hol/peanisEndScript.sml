Theory peanisEnd
Ancestors
  peanisBytes peanisSem list
Libs
  bossLib

Theorem bytes_nat_valid:
  !bytes. verify_bytes bytes ==>
    ?nodes ti pi p d.
      parse_stream bytes = SOME (nodes,ti,pi) /\
      select nodes ti pi = SOME (p,d) /\
      fscoped p 0 0 /\ first p /\ pa_derives [] p /\
      !r w. holds p r w
Proof
  rpt strip_tac >> drule bytes_sound >> strip_tac >>
  qexistsl_tac [`nodes`,`ti`,`pi`,`p`,`d`] >> simp [] >>
  drule derives_valid >> simp []
QED
