Theory peanisVerifiedProg
Ancestors
  peanisPaProg peanisFast peanisWire peanisBytes peanisTarget ast_sexp mlsexp sptree
Libs
  preamble ml_progLib ml_translatorLib mlstringSyntax

val _ = translation_extends "peanisPaProg";
Definition pa_length_def:
  (pa_length [] = 0) /\
  (pa_length (x::xs) = SUC (pa_length xs))
End
Theorem pa_length_eq:
  !xs. pa_length xs = LENGTH xs
Proof
  Induct >> simp [pa_length_def]
QED
Definition pa_append_def:
  (pa_append [] ys = ys) /\
  (pa_append (x::xs) ys = x::pa_append xs ys)
End
Theorem pa_append_eq:
  !xs ys. pa_append xs ys = xs ++ ys
Proof
  Induct >> simp [pa_append_def]
QED
val _ = translate pa_length_def;
val _ = translate pa_append_def;
val _ = translate (arity_def |> REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]);
val _ = translate construct_def;
val _ = translate mkconst_def;
val _ = translate (apply_def |> REWRITE_RULE [GSYM pa_length_eq,GSYM pa_append_eq]);
val _ = translate prior_def;
val _ = translate take_line_def;
val _ = translate split_space_def;
val _ = translate digits_def;
val _ = translate decimal_def;
val _ = translate parse_row_def;
val _ = translate parse_rows_def;
val _ = translate parse_root_def;
val _ = translate parse_stream_def;
val _ = translate arithmeticTheory.EVEN_MOD2;
val _ = translate sptreeTheory.lookup_def;
val _ = translate sptreeTheory.insert_def;
val _ = translate get_fast_def;
val _ = translate row_fast_def;
val _ = translate decode_fast_def;
val _ = translate select_fast_def;
val _ = translate verify_fast_against_def;
val _ = translate authorized_formula_def;

Definition verify_authorized_def:
  verify_authorized bytes = verify_fast_against authorized_formula bytes
End
Theorem verify_authorized_sound:
  !bytes. verify_authorized bytes ==>
    ?nodes ti pi d. parse_stream bytes = SOME (nodes,ti,pi) /\
      select nodes ti pi = SOME (authorized_formula,d) /\
      fscoped authorized_formula 0 0 /\ first authorized_formula /\
      pa_derives [] authorized_formula /\ !r w. holds authorized_formula r w
Proof
  rpt strip_tac >> fs [verify_authorized_def] >> drule verify_fast_sound >> simp []
QED
val verify_certificate = translate verify_authorized_def;
val _ = save_thm ("verify_certificate",verify_certificate);
val _ = print_thm verify_certificate;

val prog = ml_progLib.get_prog (get_ml_prog_state());
val verified_prog_def = Define `verified_prog = ^prog`;
Definition verified_sexp_def:
  verified_sexp = mlsexp$sexp_to_string (from_dec_list verified_prog)
End
Theorem verified_sexp_roundtrip:
  OPTION_BIND (mlsexp$fromString verified_sexp) to_dec_list = SOME verified_prog
Proof
  simp [verified_sexp_def,fromString_sexp_to_string,to_from_dec_list_ok]
QED
Theorem verified_compiler_parser_input:
  mlsexp$parse (explode verified_sexp) =
    INR (from_dec_list verified_prog,[]) /\
  to_dec_list (from_dec_list verified_prog) = SOME verified_prog
Proof
  conj_tac
  >- (qspec_then `[]` (qspec_then `from_dec_list verified_prog` mp_tac) parse_sexp_to_string >>
      simp [verified_sexp_def])
  >- simp [to_from_dec_list_ok]
QED
