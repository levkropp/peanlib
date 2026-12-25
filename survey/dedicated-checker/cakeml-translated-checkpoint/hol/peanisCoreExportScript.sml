Theory peanisCoreExport
Ancestors
  peanisPaProg ast_sexp mlsexp
Libs
  preamble mlstringSyntax

Definition core_sexp_def:
  core_sexp = mlsexp$sexp_to_string (from_dec_list peanis_prog)
End
Theorem core_compiler_parser_input:
  mlsexp$parse (explode core_sexp) = INR (from_dec_list peanis_prog,[]) /\
  to_dec_list (from_dec_list peanis_prog) = SOME peanis_prog
Proof
  conj_tac
  >- (qspec_then `[]` (qspec_then `from_dec_list peanis_prog` mp_tac) parse_sexp_to_string >>
      simp [core_sexp_def])
  >- simp [to_from_dec_list_ok]
QED
val th = EVAL ``core_sexp``;
val payload = mlstringSyntax.dest_mlstring (rhs (concl th));
val out = TextIO.openOut "peanis-core-certified.sexp";
val _ = TextIO.output(out,payload);
val _ = TextIO.closeOut out;
val _ = print ("Core certified compiler input bytes: "^Int.toString(size payload)^"\n");
