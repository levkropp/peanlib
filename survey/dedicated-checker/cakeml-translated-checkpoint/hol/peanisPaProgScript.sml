Theory peanisPaProg
Ancestors
  peanisPa
Libs
  preamble ml_progLib ml_translatorLib

(* This is the real proof-producing HOL -> CakeML translation path.
   The translator theorem, not any hand source match, is the application
   refinement receipt. *)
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
val prog = ml_progLib.get_prog (get_ml_prog_state());
val peanis_prog_def = Define `peanis_prog = ^prog`;
