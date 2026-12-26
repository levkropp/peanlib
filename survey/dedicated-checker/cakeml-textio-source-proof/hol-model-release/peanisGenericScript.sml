Theory peanisGeneric
Ancestors
  peanisFast peanisTarget peanisLexProof peanisBytes peanisWire peanisPa peanisSem
Libs
  bossLib BasicProvers

Definition target_nodes_ok_def:
  (target_nodes_ok [] = T) /\
  (target_nodes_ok (LitN n::rs) = target_nodes_ok rs) /\
  (target_nodes_ok (ConstTag k::rs) = (k <= 10 /\ target_nodes_ok rs)) /\
  (target_nodes_ok (ApplyNode f a::rs) = target_nodes_ok rs)
End
Definition parse_target_prefix_def:
  parse_target_prefix inp =
    case take_line inp of NONE=>NONE | SOME (line,rest)=>
      case split_space line of [hdr;cnt]=>
        if hdr <> [77;49;50;45;84;65;82;71;69;84;45;49] then NONE else
        (case decimal cnt of NONE=>NONE | SOME n=>
          if 2000000 < n then NONE else
          case parse_rows n rest of NONE=>NONE | SOME (nodes,tail)=>
            if ~target_nodes_ok nodes then NONE else
            case parse_root 84 tail of NONE=>NONE | SOME (ti,rem)=>
              if ti<n then SOME (nodes,ti,rem) else NONE)
      | _=>NONE
End
Definition target_root_def:
  target_root nodes ti =
    case decode_fast nodes 0 LN of NONE=>NONE | SOME (n,t)=>
      case get_fast t ti of SOME (VForm p)=>
        if fscoped p 0 0 /\ first p then SOME p else NONE
      | _=>NONE
End
Definition parse_target_stream_def:
  parse_target_stream auth =
    case parse_target_prefix auth of SOME (nodes,ti,[])=>target_root nodes ti
      | _=>NONE
End
Definition verify_generic_def:
  verify_generic bytes =
    case parse_target_prefix bytes of NONE=>F | SOME (nodes,ti,rest)=>
      case target_root nodes ti of NONE=>F | SOME p=>verify_fast_against p rest
End

Theorem take_line_append:
  !inp line tail suffix. take_line inp = SOME (line,tail) ==>
    take_line (inp ++ suffix) = SOME (line,tail ++ suffix)
Proof
  Induct >> rw [take_line_def,AllCaseEqs()] >> fs [] >>
  metis_tac []
QED

Theorem parse_rows_append:
  !n inp nodes tail suffix. parse_rows n inp = SOME (nodes,tail) ==>
    parse_rows n (inp ++ suffix) = SOME (nodes,tail ++ suffix)
Proof
  Induct >> rw [parse_rows_def,AllCaseEqs()] >> fs [] >>
  imp_res_tac take_line_append >> fs [] >> metis_tac []
QED
Theorem parse_root_append:
  !ch inp i tail suffix. parse_root ch inp = SOME (i,tail) ==>
    parse_root ch (inp ++ suffix) = SOME (i,tail ++ suffix)
Proof
  rw [parse_root_def,AllCaseEqs()] >> fs [] >>
  imp_res_tac take_line_append >> fs []
QED
Theorem parse_target_prefix_append:
  !inp nodes ti rem suffix. parse_target_prefix inp = SOME (nodes,ti,rem) ==>
    parse_target_prefix (inp ++ suffix) = SOME (nodes,ti,rem ++ suffix)
Proof
  rw [parse_target_prefix_def,AllCaseEqs()] >> fs [] >>
  imp_res_tac take_line_append >> fs [] >>
  imp_res_tac parse_rows_append >> fs [] >>
  imp_res_tac parse_root_append >> fs []
QED
Theorem verify_generic_exact:
  !auth expected proof. parse_target_stream auth = SOME expected ==>
    (verify_generic (auth ++ proof) = verify_fast_against expected proof)
Proof
  rw [parse_target_stream_def,AllCaseEqs()] >> fs [] >>
  imp_res_tac parse_target_prefix_append >>
  simp [verify_generic_def]
QED
Theorem generic_authorized_sound:
  !auth expected proof. parse_target_stream auth = SOME expected /\
    verify_generic (auth ++ proof) ==>
      ?nodes ti pi d. parse_stream proof = SOME (nodes,ti,pi) /\
      select nodes ti pi = SOME (expected,d) /\ fscoped expected 0 0 /\
      first expected /\ pa_derives [] expected /\ !r w. holds expected r w
Proof
  metis_tac [verify_generic_exact,verify_fast_sound]
QED

Definition generic_record_def:
  generic_record bytes =
    if verify_generic bytes then
      [65;67;67;69;80;84;45;80;65;45;65;85;84;72;45;49;10] ++ bytes ++
      [69;78;68;45;80;65;45;65;67;67;69;80;84;45;49;10]
    else [82;69;74;69;67;84;45;80;65;45;49;10]
End
Definition generic_host_accept_def:
  generic_host_accept auth proof success out <=>
    success /\ out =
      [65;67;67;69;80;84;45;80;65;45;65;85;84;72;45;49;10] ++
      auth ++ proof ++ [69;78;68;45;80;65;45;65;67;67;69;80;84;45;49;10]
End
Theorem generic_host_sound:
  !auth expected proof success.
    parse_target_stream auth = SOME expected /\
    generic_host_accept auth proof success (generic_record (auth ++ proof)) ==>
      ?nodes ti pi d. parse_stream proof = SOME (nodes,ti,pi) /\
      select nodes ti pi = SOME (expected,d) /\ fscoped expected 0 0 /\
      first expected /\ pa_derives [] expected /\ !r w. holds expected r w
Proof
  rw [generic_host_accept_def,generic_record_def] >>
  metis_tac [generic_authorized_sound]
QED
