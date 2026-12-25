load "peanisGenericWrapperTheory";
val ths =
  [("take_line_append",peanisGenericTheory.take_line_append),
   ("parse_rows_append",peanisGenericTheory.parse_rows_append),
   ("parse_root_append",peanisGenericTheory.parse_root_append),
   ("parse_target_prefix_append",peanisGenericTheory.parse_target_prefix_append),
   ("verify_generic_exact",peanisGenericTheory.verify_generic_exact),
   ("generic_authorized_sound",peanisGenericTheory.generic_authorized_sound),
   ("generic_host_sound",peanisGenericTheory.generic_host_sound),
   ("verify_generic_certificate",peanisGenericProgTheory.verify_generic_certificate),
   ("full_compiler_parser_input",peanisGenericWrapperTheory.full_compiler_parser_input)];
fun audit (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
  print (name ^ " hypotheses=" ^ Int.toString(length(hyp th)) ^ " tags=[" ^ String.concatWith "," oracles ^ "] axioms=[" ^ String.concatWith "," axioms ^ "]\n");
  if null(hyp th) andalso List.all(fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected hypothesis, oracle or axiom" end;
List.app audit ths;
print "PASS generic authorization and exact compiler input audit\n";
