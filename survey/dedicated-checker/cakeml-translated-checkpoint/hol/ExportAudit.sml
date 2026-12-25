load "peanisFullExportTheory";
load "peanisCoreExportTheory";
val ths=[("core_compiler_parser_input",peanisCoreExportTheory.core_compiler_parser_input),("exact_serialized_ast",peanisFullExportTheory.exact_serialized_ast),("verified_compiler_parser_input",peanisVerifiedProgTheory.verified_compiler_parser_input)];
fun audit (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in print (name ^ " hypotheses="^Int.toString(length(hyp th))^" tags=[" ^ String.concatWith "," oracles ^ "] axioms=[" ^ String.concatWith "," axioms ^ "]\n"); if null (hyp th) andalso List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected precondition/oracle/axiom" end;
List.app audit ths;
print "PASS serialized AST theorem audit\n";
