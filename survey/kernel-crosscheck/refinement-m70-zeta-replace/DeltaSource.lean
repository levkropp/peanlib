import AppSource
import ExactDelta
import DeltaGrammar
namespace RustDelta
open RustApp
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem source_delta_info : parseApp ExactDelta.infoRust DeltaGrammar.infoRust=true := by rfl
theorem source_delta_memo : parseApp ExactDelta.memoRust DeltaGrammar.memoRust=true := by rfl
theorem source_delta_select : parseApp ExactDelta.selectRust DeltaGrammar.selectRust=true := by rfl
theorem source_safe : parseApp ExactDelta.safeRust DeltaGrammar.safeRust=true := by rfl
theorem source_decl_value : parseApp ExactDelta.valueRust DeltaGrammar.valueRust=true := by rfl
theorem source_decl_header : parseApp ExactDelta.headerRust DeltaGrammar.headerRust=true := by rfl
#print axioms source_delta_info
#print axioms source_delta_memo
#print axioms source_delta_select
#print axioms source_safe
#print axioms source_decl_value
#print axioms source_decl_header
end RustDelta
