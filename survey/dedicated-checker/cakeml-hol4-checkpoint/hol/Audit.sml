load "peanisEndTheory";
val ths = [("check_sound",peanisPaTheory.check_sound),("accept_sound",peanisPaTheory.accept_sound),("verify_sound",peanisWireTheory.verify_sound),("bytes_sound",peanisBytesTheory.bytes_sound),("derives_valid",peanisSemTheory.derives_valid),("accepted_nat_valid",peanisSemTheory.accepted_nat_valid),("bytes_nat_valid",peanisEndTheory.bytes_nat_valid)];
fun audit (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in print (name ^ " tags=[" ^ String.concatWith "," oracles ^ "] axioms=[" ^ String.concatWith "," axioms ^ "]\n"); if List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected oracle or axiom" end;
List.app audit ths;
print "PASS seven official HOL4 theorem tags; only normal DISK_THM markers, no external or cheat oracle, no explicit axioms\n";
