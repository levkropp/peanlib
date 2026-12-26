import AppSource
import ExactInd
import IndGrammar
namespace RustInd
open RustApp
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem source_names : parseApp ExactInd.namesRust IndGrammar.namesRust=true := by rfl
theorem source_occ : parseApp ExactInd.occRust IndGrammar.occRust=true := by rfl
theorem source_valid_app : parseApp ExactInd.validRust IndGrammar.validRust=true := by rfl
theorem source_valid_any : parseApp ExactInd.validAnyRust IndGrammar.validAnyRust=true := by rfl
theorem source_pi : parseApp ExactInd.piRust IndGrammar.piRust=true := by rfl
theorem source_positive : parseApp ExactInd.positiveRust IndGrammar.positiveRust=true := by rfl
theorem source_block : parseApp ExactInd.blockRust IndGrammar.blockRust=true := by rfl
theorem source_same_cval : parseApp ExactInd.sameCvalRust IndGrammar.sameCvalRust=true := by rfl
theorem source_same_const : parseApp ExactInd.sameConstRust IndGrammar.sameConstRust=true := by rfl
theorem source_same_block : parseApp ExactInd.sameBlockRust IndGrammar.sameBlockRust=true := by rfl
#print axioms source_names
#print axioms source_occ
#print axioms source_valid_app
#print axioms source_valid_any
#print axioms source_pi
#print axioms source_positive
#print axioms source_block
#print axioms source_same_cval
#print axioms source_same_const
#print axioms source_same_block
end RustInd
