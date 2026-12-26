Theory peanisTextIOAST
Ancestors
  peanisTextIOSpec ast_sexp mlsexp
Libs
  preamble ml_progLib ml_translatorLib mlstringSyntax

val _ = translation_extends "peanisTextIOSpec";
val st = get_ml_prog_state ();
val prog = ml_progLib.get_prog st;
val io_decls_def = Define `io_decls = ^prog`;
val code_state = ml_progLib.get_thm st;
val _ = save_thm ("io_declaration_state",code_state);
Definition io_main_program_def:
  io_main_program = io_decls ++
    [Dlet NoLocs (Pcon NONE []) (App Opapp [Var (Short «pa_main»); Con NONE []])]
End
Definition io_program_sexp_def:
  io_program_sexp = mlsexp$sexp_to_string (from_dec_list io_main_program)
End
Theorem io_program_parser_input:
  mlsexp$parse (explode io_program_sexp) = INR (from_dec_list io_main_program,[]) /\
  to_dec_list (from_dec_list io_main_program) = SOME io_main_program
Proof
  conj_tac
  >- (qspec_then `[]` (qspec_then `from_dec_list io_main_program` mp_tac) parse_sexp_to_string >>
      simp [io_program_sexp_def])
  >- simp [to_from_dec_list_ok]
QED
(* The exact generated HOL AST, not a hand-reconstructed list. The official
   compiler's S-expression parser theorem applies to io_program_sexp.
   This extraction is the entire declaration term and explicit main call;
   the application I/O theorem is about the closure in io_declaration_state.
   Machine code / loader / FFI semantics still require separate theorems. *)
val _ = Globals.max_print_depth := 1000000;
val _ = Globals.linewidth := 140;
val ast = rhs (concl (SIMP_RULE (srw_ss()) [io_decls_def] io_main_program_def));
val out = TextIO.openOut "peanis-actual-textio-hol-ast.txt";
val _ = TextIO.output(out,term_to_string ast ^ "\n");
val _ = TextIO.closeOut out;
val _ = print ("Generated declaration count: "^Int.toString(length (#1 (listSyntax.dest_list ast)))^"\n");
