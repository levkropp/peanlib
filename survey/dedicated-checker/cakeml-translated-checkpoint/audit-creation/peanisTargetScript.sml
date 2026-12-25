Theory peanisTarget
Ancestors
  peanisEnd peanisBytes peanisWire peanisPa peanisSem
Libs
  bossLib

Definition verify_against_def:
  verify_against expected bytes =
    case parse_stream bytes of
      NONE => F
    | SOME (nodes,ti,pi) =>
      case select nodes ti pi of NONE=>F | SOME (p,d)=> (p=expected /\ accept p d)
End
Theorem against_sound:
  !expected bytes. verify_against expected bytes ==>
    ?nodes ti pi d. parse_stream bytes = SOME (nodes,ti,pi) /\
      select nodes ti pi = SOME (expected,d) /\ fscoped expected 0 0 /\
      first expected /\ pa_derives [] expected /\ !r w. holds expected r w
Proof
  rw [verify_against_def] >>
  Cases_on `parse_stream bytes` >> fs [] >> PairCases_on `x` >> fs [] >>
  Cases_on `select x0 x1 x2` >> fs [] >> PairCases_on `x` >> fs [] >>
  qpat_x_assum `_ = expected` SUBST_ALL_TAC >>
  qpat_x_assum `accept _ _` (fn th => ASSUME_TAC (MATCH_MP accept_sound th) >> ASSUME_TAC (MATCH_MP accepted_nat_valid th)) >> fs []
QED
Theorem wrong_target_rejected:
  !expected bytes nodes ti pi p d.
    parse_stream bytes = SOME (nodes,ti,pi) /\
    select nodes ti pi = SOME (p,d) /\ p <> expected ==>
    ~verify_against expected bytes
Proof
  rw [verify_against_def] >> fs []
QED

Definition authorized_formula_def:
  authorized_formula = PAllN (PAllN (PAllN (PAllN (PAllN (PAllN (PAllN (PImp (PImp (PAllN (PImp (PEq (PAdd (PSucc (PZero)) (PVar 0)) (PVar 7)) (PBot))) (PBot)) (PImp (PImp (PAllN (PImp (PEq (PAdd (PVar 6) (PVar 0)) (PSucc (PAdd (PVar 5) (PVar 4)))) (PBot))) (PBot)) (PImp (PImp (PImp (PImp (PEq (PVar 6) (PZero)) (PEq (PVar 2) (PZero))) (PImp (PImp (PImp (PAllN (PImp (PEq (PAdd (PSucc (PZero)) (PVar 0)) (PVar 7)) (PBot))) (PBot)) (PImp (PAllN (PImp (PImp (PImp (PImp (PAllN (PImp (PEq (PAdd (PSucc (PVar 1)) (PVar 0)) (PVar 8)) (PBot))) (PBot)) (PImp (PEq (PAdd (PMul (PVar 7) (PVar 3)) (PVar 0)) (PVar 5)) (PBot))) (PBot)) (PBot))) (PBot))) (PBot))) (PBot)) (PImp (PImp (PImp (PImp (PEq (PVar 6) (PZero)) (PEq (PVar 1) (PZero))) (PImp (PImp (PImp (PAllN (PImp (PEq (PAdd (PSucc (PZero)) (PVar 0)) (PVar 7)) (PBot))) (PBot)) (PImp (PAllN (PImp (PImp (PImp (PImp (PAllN (PImp (PEq (PAdd (PSucc (PVar 1)) (PVar 0)) (PVar 8)) (PBot))) (PBot)) (PImp (PEq (PAdd (PMul (PVar 7) (PVar 2)) (PVar 0)) (PVar 4)) (PBot))) (PBot)) (PBot))) (PBot))) (PBot))) (PBot)) (PImp (PImp (PImp (PImp (PEq (PVar 6) (PZero)) (PEq (PVar 0) (PZero))) (PImp (PImp (PImp (PAllN (PImp (PEq (PAdd (PSucc (PZero)) (PVar 0)) (PVar 7)) (PBot))) (PBot)) (PImp (PAllN (PImp (PImp (PImp (PImp (PAllN (PImp (PEq (PAdd (PSucc (PVar 1)) (PVar 0)) (PVar 8)) (PBot))) (PBot)) (PImp (PEq (PAdd (PMul (PVar 7) (PVar 1)) (PVar 0)) (PVar 6)) (PBot))) (PBot)) (PBot))) (PBot))) (PBot))) (PBot)) (PImp (PAllN (PImp (PEq (PAdd (PVar 1) (PVar 0)) (PSucc (PAdd (PVar 3) (PVar 2)))) (PBot))) (PBot)))))))))))))
End
Definition authorized_rows_def:
  authorized_rows = [ConstTag 1;ConstTag 2;ApplyNode 1 0;LitN 0;ConstTag 0;ApplyNode 4 3;ConstTag 3;ApplyNode 6 2;ApplyNode 7 5;LitN 7;ApplyNode 4 9;ConstTag 6;ApplyNode 11 8;ApplyNode 12 10;ConstTag 5;ConstTag 8;ApplyNode 15 13;ApplyNode 16 14;ConstTag 9;ApplyNode 18 17;ApplyNode 15 19;ApplyNode 20 14;LitN 6;ApplyNode 4 22;ApplyNode 6 23;ApplyNode 24 5;LitN 5;ApplyNode 4 26;LitN 4;ApplyNode 4 28;ApplyNode 6 27;ApplyNode 30 29;ApplyNode 1 31;ApplyNode 11 25;ApplyNode 33 32;ApplyNode 15 34;ApplyNode 35 14;ApplyNode 18 36;ApplyNode 15 37;ApplyNode 38 14;ApplyNode 11 23;ApplyNode 40 0;LitN 2;ApplyNode 4 42;ApplyNode 11 43;ApplyNode 44 0;ApplyNode 15 41;ApplyNode 46 45;LitN 1;ApplyNode 4 48;ApplyNode 1 49;ApplyNode 6 50;ApplyNode 51 5;LitN 8;ApplyNode 4 53;ApplyNode 11 52;ApplyNode 55 54;ApplyNode 15 56;ApplyNode 57 14;ApplyNode 18 58;ApplyNode 15 59;ApplyNode 60 14;LitN 3;ApplyNode 4 62;ConstTag 4;ApplyNode 64 10;ApplyNode 65 63;ApplyNode 6 66;ApplyNode 67 5;ApplyNode 11 68;ApplyNode 69 27;ApplyNode 15 70;ApplyNode 71 14;ApplyNode 15 61;ApplyNode 73 72;ApplyNode 15 74;ApplyNode 75 14;ApplyNode 15 76;ApplyNode 77 14;ApplyNode 18 78;ApplyNode 15 79;ApplyNode 80 14;ApplyNode 15 21;ApplyNode 82 81;ApplyNode 15 83;ApplyNode 84 14;ApplyNode 15 47;ApplyNode 86 85;ApplyNode 15 87;ApplyNode 88 14;ApplyNode 11 49;ApplyNode 90 0;ApplyNode 46 91;ApplyNode 65 43;ApplyNode 6 93;ApplyNode 94 5;ApplyNode 11 95;ApplyNode 96 29;ApplyNode 15 97;ApplyNode 98 14;ApplyNode 73 99;ApplyNode 15 100;ApplyNode 101 14;ApplyNode 15 102;ApplyNode 103 14;ApplyNode 18 104;ApplyNode 15 105;ApplyNode 106 14;ApplyNode 82 107;ApplyNode 15 108;ApplyNode 109 14;ApplyNode 15 92;ApplyNode 111 110;ApplyNode 15 112;ApplyNode 113 14;ApplyNode 11 5;ApplyNode 115 0;ApplyNode 46 116;ApplyNode 65 49;ApplyNode 6 118;ApplyNode 119 5;ApplyNode 11 120;ApplyNode 121 23;ApplyNode 15 122;ApplyNode 123 14;ApplyNode 73 124;ApplyNode 15 125;ApplyNode 126 14;ApplyNode 15 127;ApplyNode 128 14;ApplyNode 18 129;ApplyNode 15 130;ApplyNode 131 14;ApplyNode 82 132;ApplyNode 15 133;ApplyNode 134 14;ApplyNode 15 117;ApplyNode 136 135;ApplyNode 15 137;ApplyNode 138 14;ApplyNode 6 49;ApplyNode 140 5;ApplyNode 6 63;ApplyNode 142 43;ApplyNode 1 143;ApplyNode 11 141;ApplyNode 145 144;ApplyNode 15 146;ApplyNode 147 14;ApplyNode 18 148;ApplyNode 15 149;ApplyNode 150 14;ApplyNode 15 139;ApplyNode 152 151;ApplyNode 15 114;ApplyNode 154 153;ApplyNode 15 89;ApplyNode 156 155;ApplyNode 15 39;ApplyNode 158 157;ApplyNode 82 159;ApplyNode 18 160;ApplyNode 18 161;ApplyNode 18 162;ApplyNode 18 163;ApplyNode 18 164;ApplyNode 18 165;ApplyNode 18 166]
End
Theorem exact_authorized_rows:
  (case decode authorized_rows [] of NONE=>NONE | SOME vals=>fetch vals 167) =
    SOME (VForm authorized_formula)
Proof
  EVAL_TAC
QED

fun audit_created (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
 print ("CREATION AUDIT "^name^" tags=["^String.concatWith "," oracles^"] axioms=["^String.concatWith "," axioms^"]\n");
 if List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected theorem oracle/axiom" end;
val _ = List.app audit_created [("against_sound",against_sound),("wrong_target_rejected",wrong_target_rejected),("exact_authorized_rows",exact_authorized_rows)];
