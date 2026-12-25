Theory peanisGenericProg
Ancestors
  peanisVerifiedProg peanisGeneric ast_sexp mlsexp
Libs
  preamble ml_progLib ml_translatorLib mlstringSyntax

val _ = translation_extends "peanisVerifiedProg";
val _ = translate target_nodes_ok_def;
val _ = translate parse_target_prefix_def;
val _ = translate target_root_def;
val verify_generic_certificate = translate verify_generic_def;
val _ = save_thm ("verify_generic_certificate",verify_generic_certificate);
val _ = print_thm verify_generic_certificate;
val prog = ml_progLib.get_prog (get_ml_prog_state());
val generic_prog_def = Define `generic_prog = ^prog`;
