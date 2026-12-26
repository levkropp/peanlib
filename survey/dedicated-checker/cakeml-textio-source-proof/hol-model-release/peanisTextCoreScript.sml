Theory peanisTextCore
Ancestors
  TextIOProg peanisRecordText peanisPa peanisGeneric peanisFast peanisWire peanisBytes peanisTarget
Libs
  preamble ml_progLib ml_translatorLib mlstringSyntax cfLib basisFunctionsLib

(* This is the real proof-producing HOL -> CakeML translation path.
   The translator theorem, not any hand source match, is the application
   refinement receipt. *)
val _ = translation_extends "TextIOProg";
val _ = translate ts_def;
val _ = translate tup_def;
val _ = translate liftN_def;
val _ = translate liftS_def;
val _ = translate fs_def;
val _ = translate atN_def;
val _ = translate upN_def;
val _ = translate step_def;
val _ = translate neg_def;
val _ = translate first_def;
val _ = translate arith_def;
val _ = translate tscoped_def;
val _ = translate fscoped_def;
val _ = translate claim_def;
val _ = translate inductionAx_def;
val _ = translate ml_translatorTheory.MEMBER_def;
Definition map_up_def:
  (map_up [] = []) /\
  (map_up (p::ps) = upN p :: map_up ps)
End
Theorem map_up_eq:
  !g. map_up g = MAP upN g
Proof
  Induct >> simp [map_up_def]
QED
val _ = translate map_up_def;
val check_certificate = translate (check_def |> REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO,GSYM map_up_eq]);
val accept_certificate = translate accept_def;
val _ = save_thm ("check_certificate",check_certificate);
val _ = save_thm ("accept_certificate",accept_certificate);
val (oracles,axioms) = Tag.dest_tag (Thm.tag accept_certificate);
val _ = print ("accept_certificate tags: "^String.concatWith "," oracles^" axioms: "^String.concatWith "," axioms^"\n");
val _ = print_thm check_certificate;
val _ = print_thm accept_certificate;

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

val _ = translate target_nodes_ok_def;
val _ = translate parse_target_prefix_def;
val _ = translate target_root_def;
val _ = translate verify_generic_def;

val record_text_certificate = translate record_text_def;
val _ = save_thm ("record_text_certificate",record_text_certificate);
