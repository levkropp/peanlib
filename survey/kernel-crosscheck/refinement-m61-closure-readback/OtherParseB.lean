import OtherGrammar
namespace RustOther
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem pi_parse : parseFragment piTemplate ExactOther.piRust=some [] := by rfl
theorem let_parse : parseFragment letTemplate ExactOther.letRust=some letExprs := by rfl
theorem nat_small_parse : parseFragment natSmallTemplate ExactOther.natSmallRust=some (plainExprs false) := by rfl
theorem nat_big_parse : parseFragment natBigTemplate ExactOther.natBigRust=some (plainExprs true) := by rfl
theorem str_parse : parseFragment strTemplate ExactOther.strRust=some (plainExprs false) := by rfl
theorem mdata_parse : parseFragment mdataTemplate ExactOther.mdataRust=some passExprs := by rfl
theorem proj_parse : parseFragment projTemplate ExactOther.projRust=some passExprs := by rfl
theorem level_flags_parse : parseFragment levelFlagsTemplate ExactOther.levelFlagsRust=some flagExprs := by rfl
#print axioms pi_parse
#print axioms let_parse
#print axioms nat_small_parse
#print axioms nat_big_parse
#print axioms str_parse
#print axioms mdata_parse
#print axioms proj_parse
#print axioms level_flags_parse
end RustOther
