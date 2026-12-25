Theory peanisWrapper
Ancestors
  peanisVerifiedProg ast_sexp mlsexp
Libs
  preamble mlstringSyntax

(* Exact executable wrapper AST, not a claim of its full I/O correctness.
   The core is the proof-producing translator output. The wrapper only
   acquires bytes, calls the translated authorized verifier and prints. *)
Definition wrap_ap_def:
  wrap_ap f x = App Opapp [f;x]
End
Definition wrap_id_def:
  wrap_id n = Ident (Short n)
End
Definition wrap_long_id_def:
  wrap_long_id m n = Ident (Long m (Short n))
End
Definition runtime_wrapper_def:
  runtime_wrapper funname =
    Dlet NoLocs Pany
      (Let (SOME «pa_input»)
        (wrap_ap (wrap_long_id «TextIO» «openStdIn») (Con NONE []))
        (Let (SOME «pa_text»)
          (wrap_ap (wrap_long_id «TextIO» «inputAll») (wrap_id «pa_input»))
          (Let (SOME «pa_bytes»)
            (wrap_ap (wrap_ap (wrap_long_id «List» «map») (wrap_long_id «Char» «ord»))
                (wrap_ap (wrap_long_id «String» «explode») (wrap_id «pa_text»)))
            (If (wrap_ap (wrap_id funname) (wrap_id «pa_bytes»))
              (Let NONE (wrap_ap (wrap_long_id «TextIO» «print»)
                 (Lit (StrLit «ACCEPT-PA-1 c55be795563a4577495fc7bda7692569cdc80fa19beb9e22f8c94679eee52413\n»)))
                (Let NONE (wrap_ap (wrap_long_id «TextIO» «print») (wrap_id «pa_text»))
                  (wrap_ap (wrap_long_id «TextIO» «print») (Lit (StrLit «END-PA-ACCEPT-1\n»)))))
              (wrap_ap (wrap_long_id «TextIO» «print») (Lit (StrLit «REJECT-PA-1\n»)))))))
End
Definition full_prog_def:
  full_prog = verified_prog ++ [runtime_wrapper «verify_authorized»]
End
Definition full_sexp_def:
  full_sexp = mlsexp$sexp_to_string (from_dec_list full_prog)
End
Theorem full_compiler_parser_input:
  mlsexp$parse (explode full_sexp) = INR (from_dec_list full_prog,[]) /\
  to_dec_list (from_dec_list full_prog) = SOME full_prog
Proof
  conj_tac
  >- (qspec_then `[]` (qspec_then `from_dec_list full_prog` mp_tac) parse_sexp_to_string >> simp [full_sexp_def])
  >- simp [to_from_dec_list_ok]
QED
val sexp_th = EVAL ``full_sexp``;
val bytes = mlstringSyntax.dest_mlstring (rhs (concl sexp_th));
val output = TextIO.openOut "verified-wrapper.sexp";
val _ = TextIO.output (output, bytes);
val _ = TextIO.closeOut output;
