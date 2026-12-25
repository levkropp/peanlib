load "peanisFastTheory";
val ths = [("decode_fast_refines",peanisFastTheory.decode_fast_refines),("select_fast_exact",peanisFastTheory.select_fast_exact),("verify_fast_exact",peanisFastTheory.verify_fast_exact),("verify_fast_sound",peanisFastTheory.verify_fast_sound)];
fun audit (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in print (name ^ " tags=[" ^ String.concatWith "," oracles ^ "] axioms=[" ^ String.concatWith "," axioms ^ "]\n"); if List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected oracle or axiom" end;
List.app audit ths;
print "PASS fast constructor-table refinement audit\n";
