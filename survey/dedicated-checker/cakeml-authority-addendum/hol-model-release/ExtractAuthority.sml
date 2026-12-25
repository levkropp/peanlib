load "peanisGenericFixtureTheory";
val th = EVAL ``peanisGenericFixture$carry_authority_bytes``;
val (xs,_) = listSyntax.dest_list (rhs(concl th));
val payload = String.implode (List.map(fn t => Char.chr(Arbnum.toInt(numSyntax.dest_numeral t))) xs);
val out = BinIO.openOut "hol-authority-bytes.stream";
val _ = BinIO.output(out,Byte.stringToBytes payload);
val _ = BinIO.closeOut out;
print("Exact HOL authority bytes: "^Int.toString(size payload)^"\n");
