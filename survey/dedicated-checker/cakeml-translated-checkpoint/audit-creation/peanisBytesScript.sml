Theory peanisBytes
Ancestors
  peanisWire list arithmetic
Libs
  bossLib

(* Byte-oriented, not a tolerant JSON parser. These are precisely the lexical
   constraints of the actual M12-CONSTRUCTOR-1 stream and checker.cml. *)
Definition take_line_def:
  (take_line [] = NONE) /\
  (take_line (c::cs) =
    if c = 10 then SOME ([],cs) else
      case take_line cs of NONE => NONE | SOME (line,rest) => SOME (c::line,rest))
End

Definition split_space_def:
  (split_space [] = [[]]) /\
  (split_space (c::cs) = if c = 32 then []::split_space cs else
    case split_space cs of [] => [[c]] | token::tokens => (c::token)::tokens)
End
Definition digits_def:
  (digits [] x = SOME x) /\
  (digits (c::cs) x = if c < 48 \/ 57 < c then NONE else digits cs (10 * x + (c - 48)))
End
Definition decimal_def:
  (decimal [] = NONE) /\
  (decimal [48] = SOME 0) /\
  (decimal (48::c::cs) = NONE) /\
  (decimal cs = digits cs 0)
End

Definition parse_row_def:
  parse_row fields = case fields of
      [[78];s] => (case decimal s of NONE=>NONE | SOME n=>SOME (LitN n))
    | [[67];s] => (case decimal s of NONE=>NONE | SOME t=>if t <= 30 then SOME (ConstTag t) else NONE)
    | [[65];x;y] => (case (decimal x,decimal y) of (SOME f,SOME a)=>SOME (ApplyNode f a) | _=>NONE)
    | _ => NONE
End
Definition parse_rows_def:
  (parse_rows 0 inp = SOME ([],inp)) /\
  (parse_rows (SUC k) inp = case take_line inp of
    NONE=>NONE | SOME (line,rest) => case parse_row (split_space line) of
      NONE=>NONE | SOME node => case parse_rows k rest of
        NONE=>NONE | SOME (nodes,tail)=>SOME (node::nodes,tail))
End
Definition parse_root_def:
  parse_root ch inp = case take_line inp of
    NONE=>NONE | SOME (line,rest) => case split_space line of
      [[c];s]=>if c = ch then (case decimal s of NONE=>NONE | SOME i=>SOME (i,rest)) else NONE
    | _=>NONE
End
Definition parse_stream_def:
  parse_stream inp = case take_line inp of
    NONE=>NONE
  | SOME (line,rest) =>
      case split_space line of
        [hdr;cnt] => if hdr <> [77;49;50;45;67;79;78;83;84;82;85;67;84;79;82;45;49] then NONE
          else (case decimal cnt of NONE=>NONE | SOME n =>
            if 2000000 < n then NONE else case parse_rows n rest of
              NONE=>NONE | SOME (nodes,tail) => case parse_root 84 tail of
                NONE=>NONE | SOME (ti,tail2) => case parse_root 80 tail2 of
                  NONE=>NONE | SOME (pi,tail3) =>
                    if tail3 = [] /\ ti<n /\ pi<n then SOME (nodes,ti,pi) else NONE)
      | _=>NONE
End
Definition verify_bytes_def:
  verify_bytes bytes = case parse_stream bytes of NONE=>F | SOME (nodes,ti,pi)=>verify nodes ti pi
End

Theorem line_exact:
  !inp line rest. take_line inp = SOME (line,rest) ==> inp = line ++ [10] ++ rest
Proof
  Induct >> rw [take_line_def,AllCaseEqs()] >> metis_tac [APPEND]
QED
Theorem parse_rows_length:
  !k inp nodes tail. parse_rows k inp = SOME (nodes,tail) ==> LENGTH nodes = k
Proof
  Induct >> rw [parse_rows_def,AllCaseEqs()] >> metis_tac[LENGTH]
QED
Theorem bytes_sound:
  !bytes. verify_bytes bytes ==>
    ?nodes ti pi p d.
      parse_stream bytes = SOME (nodes,ti,pi) /\
      select nodes ti pi = SOME (p,d) /\ fscoped p 0 0 /\ first p /\ pa_derives [] p
Proof
  rw [verify_bytes_def] >> Cases_on `parse_stream bytes` >> fs [] >>
  PairCases_on `x` >> fs [] >> metis_tac [verify_sound]
QED

fun audit_created (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
 print ("CREATION AUDIT "^name^" tags=["^String.concatWith "," oracles^"] axioms=["^String.concatWith "," axioms^"]\n");
 if List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected theorem oracle/axiom" end;
val _ = List.app audit_created [("bytes_sound",bytes_sound),("line_exact",line_exact),("parse_rows_length",parse_rows_length)];
