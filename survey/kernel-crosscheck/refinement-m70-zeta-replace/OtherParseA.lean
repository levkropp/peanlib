import OtherGrammar
namespace RustOther
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem prefix_parse : parseFragment prefixTemplate ExactOther.prefixRust=some [] := by rfl
theorem bvar_parse : parseFragment bvarTemplate ExactOther.bvarRust=some bvarExprs := by rfl
theorem fvar_parse : parseFragment fvarTemplate ExactOther.fvarRust=some fvarExprs := by rfl
theorem mvar_parse : parseFragment mvarTemplate ExactOther.mvarRust=some mvarExprs := by rfl
theorem sort_parse : parseFragment sortTemplate ExactOther.sortRust=some levelExprs := by rfl
theorem const_parse : parseFragment constTemplate ExactOther.constRust=some levelExprs := by rfl
theorem app_parse : parseFragment appTemplate ExactOther.appRust=some [] := by rfl
theorem lam_parse : parseFragment lamTemplate ExactOther.lamRust=some [] := by rfl
#print axioms prefix_parse
#print axioms bvar_parse
#print axioms fvar_parse
#print axioms mvar_parse
#print axioms sort_parse
#print axioms const_parse
#print axioms app_parse
#print axioms lam_parse
end RustOther
