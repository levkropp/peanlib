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

fun audit_created (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
 print ("CREATION AUDIT "^name^" tags=["^String.concatWith "," oracles^"] axioms=["^String.concatWith "," axioms^"]\n");
 if List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected theorem oracle/axiom" end;
val _ = List.app audit_created [("bytes_nat_valid",bytes_nat_valid)];
