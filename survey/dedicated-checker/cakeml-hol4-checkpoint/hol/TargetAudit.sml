load "peanisTargetTheory";
val ths = [("against_sound",peanisTargetTheory.against_sound),("wrong_target_rejected",peanisTargetTheory.wrong_target_rejected),("exact_authorized_rows",peanisTargetTheory.exact_authorized_rows)];
fun audit (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in print (name ^ " tags=[" ^ String.concatWith "," oracles ^ "] axioms=[" ^ String.concatWith "," axioms ^ "]\n"); if List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected oracle or axiom" end;
List.app audit ths;
print "PASS target authority theorem audit\n";
