Theory peanisGenericFixtureHelpers
Ancestors
  peanisGeneric peanisBytes peanisFast peanisTarget peanisWire peanisPa sptree
Libs
  bossLib BasicProvers
Theorem parse_rows_join:
  !n input rows rest m rows2 rem.
    parse_rows n input = SOME (rows,rest) /\
    parse_rows m rest = SOME (rows2,rem) ==>
      parse_rows (n+m) input = SOME (rows++rows2,rem)
Proof
  Induct
  >- simp [parse_rows_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `take_line input` >> fs [parse_rows_def] >>
  PairCases_on `x` >> fs [] >>
  Cases_on `parse_row (split_space x0)` >> fs [] >>
  Cases_on `parse_rows n x1` >> fs [] >> PairCases_on `x'` >> fs [] >>
  simp [arithmeticTheory.ADD_CLAUSES,parse_rows_def] >>
  `parse_rows (m + n) x1 = SOME (x'0 ++ rows2,rem)` by metis_tac [arithmeticTheory.ADD_COMM] >> simp []
QED
Theorem parse_rows_merge:
  !n a rows m b rows2.
    parse_rows n a = SOME (rows,[]) /\
    parse_rows m b = SOME (rows2,[]) ==>
    parse_rows (n+m) (a ++ b) = SOME (rows++rows2,[])
Proof
  rpt strip_tac >>
  irule parse_rows_join >>
  qexists_tac `b` >>
  simp [] >>
  qspecl_then [`n`,`a`,`rows`,`[]`,`b`] mp_tac parse_rows_append >>
  simp []
QED
Theorem target_root_exact_decode:
  !nodes ti p.
    (case decode nodes [] of NONE=>NONE | SOME vals=>fetch vals ti) = SOME (VForm p) /\
    fscoped p 0 0 /\ first p ==> target_root nodes ti=SOME p
Proof
  rw[target_root_def] >>
  qspecl_then [`nodes`,`[]`,`LN`] mp_tac decode_fast_refines >>
  simp [empty_table_rel] >> Cases_on `decode nodes []` >> fs [] >>
  rw [] >> imp_res_tac get_fast_eq >> simp []
QED
Theorem parse_authority_parts:
  !h l cnt n b nodes t ti.
    take_line h = SOME (l,[]) /\
    split_space l = [[77;49;50;45;84;65;82;71;69;84;45;49];cnt] /\
    decimal cnt = SOME n /\ n <= 2000000 /\
    parse_rows n b = SOME (nodes,[]) /\ target_nodes_ok nodes /\
    parse_root 84 t = SOME (ti,[]) /\ ti < n ==>
    parse_target_stream (h ++ (b ++ t)) = target_root nodes ti
Proof
  rpt strip_tac >>
  qspecl_then [`h`,`l`,`[]`,`b ++ t`] mp_tac take_line_append >>
  qspecl_then [`n`,`b`,`nodes`,`[]`,`t`] mp_tac parse_rows_append >>
  simp [parse_target_stream_def,parse_target_prefix_def]
QED
