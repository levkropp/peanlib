load "peanisGenericFixtureTheory";
load "peanisRecordTextTheory";
val ths = [("parse_rows_join",peanisGenericFixtureHelpersTheory.parse_rows_join),
 ("parse_rows_merge",peanisGenericFixtureHelpersTheory.parse_rows_merge),
 ("target_root_exact_decode",peanisGenericFixtureHelpersTheory.target_root_exact_decode),
 ("parse_authority_parts",peanisGenericFixtureHelpersTheory.parse_authority_parts),
 ("exact_rows_chunks",peanisGenericFixtureTheory.exact_rows_chunks),
 ("exact_target_root",peanisGenericFixtureTheory.exact_target_root),
 ("exact_carry_authority",peanisGenericFixtureTheory.exact_carry_authority),
 ("record_text_bytes",peanisRecordTextTheory.record_text_bytes)];
fun audit (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
 print (name ^ " hypotheses=" ^ Int.toString(length(hyp th)) ^ " tags=[" ^ String.concatWith "," oracles ^ "] axioms=[" ^ String.concatWith "," axioms ^ "]\n");
 if null(hyp th) andalso List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected hypothesis/oracle/axiom" end;
List.app audit ths;
print "PASS exact carry authority parser and record audit\n";
