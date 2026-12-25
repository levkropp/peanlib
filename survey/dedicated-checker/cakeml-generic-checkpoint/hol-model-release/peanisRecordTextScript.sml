Theory peanisRecordText
Ancestors
  peanisGeneric mlstring
Libs
  preamble

Definition record_text_def:
  record_text text =
    if verify_generic (MAP ORD (explode text)) then
      strcat «ACCEPT-PA-AUTH-1\n» (strcat text «END-PA-ACCEPT-1\n»)
    else «REJECT-PA-1\n»
End
Theorem record_text_bytes:
  !text. MAP ORD (explode (record_text text)) =
    generic_record (MAP ORD (explode text))
Proof
  rw [record_text_def,generic_record_def] >> EVAL_TAC >> simp []
QED
