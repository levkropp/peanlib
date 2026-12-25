Theory peanisFullExport
Ancestors
  peanisVerifiedProg
Libs
  preamble mlstringSyntax

val th = EVAL ``verified_sexp``;
val payload = mlstringSyntax.dest_mlstring (rhs (concl th));
val out = TextIO.openOut "peanis-authorized-certified.sexp";
val _ = TextIO.output(out,payload);
val _ = TextIO.closeOut out;
val _ = print ("Full authorized certified compiler input bytes: "^Int.toString(size payload)^"\n");
val _ = save_thm ("exact_serialized_ast",th);
