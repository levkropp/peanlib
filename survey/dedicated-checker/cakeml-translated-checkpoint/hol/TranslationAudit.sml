load "peanisVerifiedProgTheory";
load "peanisRecordTheory";
val ths = [("check_certificate",peanisPaProgTheory.check_certificate),("accept_certificate",peanisPaProgTheory.accept_certificate),("verify_certificate",peanisVerifiedProgTheory.verify_certificate),("verify_authorized_sound",peanisVerifiedProgTheory.verify_authorized_sound),("verified_sexp_roundtrip",peanisVerifiedProgTheory.verified_sexp_roundtrip),("verified_compiler_parser_input",peanisVerifiedProgTheory.verified_compiler_parser_input),("host_resource_failure",peanisRecordTheory.host_resource_failure),("host_exact_record",peanisRecordTheory.host_exact_record),("host_positive_sound",peanisRecordTheory.host_positive_sound)];
fun audit (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
  print (name ^ " hypotheses="^Int.toString(length(hyp th))^" tags=[" ^ String.concatWith "," oracles ^ "] axioms=[" ^ String.concatWith "," axioms ^ "]\n");
  if null (hyp th) andalso List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected precondition/oracle/axiom" end;
List.app audit ths;
val _ = Globals.max_print_depth := ~1;
val ast = rhs (concl peanisVerifiedProgTheory.verified_prog_def);
val out = TextIO.openOut "peanis-authorized-hol-ast.txt";
val _ = TextIO.output(out,term_to_string ast ^ "\n");
val _ = TextIO.closeOut out;
print "PASS exact translation and host record theorem audit\n";
