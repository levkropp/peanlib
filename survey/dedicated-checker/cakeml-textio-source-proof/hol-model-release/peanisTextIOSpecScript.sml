Theory peanisTextIOSpec
Ancestors
  peanisTextCore TextIOProof cfApp std_prelude ml_translator
Libs
  preamble ml_progLib ml_translatorLib cfLib basisFunctionsLib

val _ = translation_extends "peanisTextCore";

Quote add_cakeml:
  fun pa_main u =
    case TextIO.inputAllFrom None of
      None => TextIO.print "REJECT-PA-1\n"
    | Some text => TextIO.print (record_text text);
End

Theorem pa_main_spec:
  stdin_content iofs = SOME text ==>
  app (p:'ffi ffi_proj) ^(fetch_v "pa_main" (get_ml_prog_state())) [uv]
    (STDIO iofs)
    (POSTv rv. &(UNIT_TYPE () rv) *
       STDIO (add_stdout (fastForwardFD iofs 0) (record_text (implode text))))
Proof
  strip_tac >>
  xcf "pa_main" (get_ml_prog_state()) >>
  xlet_auto >- (xcon >> xsimpl) >>
  xlet `POSTv sv. &OPTION_TYPE STRING_TYPE (SOME (implode text)) sv * STDIO (fastForwardFD iofs 0)` >-
    (xapp_spec inputAllFrom_NONE_spec >> xsimpl >> fs [OPTION_TYPE_def]) >>
  fs [OPTION_TYPE_def] >>
  xmatch >>
  xlet_auto >- xsimpl >>
  xapp >> xsimpl
QED

