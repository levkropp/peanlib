import AppSource
import ExactRec
import RecGrammar
namespace RustRec
open RustApp
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem source_run : parseApp ExactRec.runRust RecGrammar.runRust=true := by rfl
theorem source_fields : parseApp ExactRec.fieldsRust RecGrammar.fieldsRust=true := by rfl
theorem source_rules : parseApp ExactRec.rulesRust RecGrammar.rulesRust=true := by rfl
theorem source_declare : parseApp ExactRec.declareRust RecGrammar.declareRust=true := by rfl
theorem source_check : parseApp ExactRec.checkRust RecGrammar.checkRust=true := by rfl
theorem source_preserve : parseApp ExactRec.preserveRust RecGrammar.preserveRust=true := by rfl
theorem source_infos_A : parseApp ExactRec.infosARust RecGrammar.infosARust=true := by rfl
theorem source_infos_B1 : parseApp ExactRec.infosB1Rust RecGrammar.infosB1Rust=true := by rfl
theorem source_infos_B2 : parseApp ExactRec.infosB2Rust RecGrammar.infosB2Rust=true := by rfl
#print axioms source_run
#print axioms source_fields
#print axioms source_rules
#print axioms source_declare
#print axioms source_check
#print axioms source_preserve
#print axioms source_infos_A
#print axioms source_infos_B1
#print axioms source_infos_B2
end RustRec
