import AppSource
import ExactReplace
import ReplaceGrammar
namespace RustZeta
open RustApp
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem source_bind : parseApp ExactReplace.bindRust ReplaceGrammar.bindRust=true := by rfl
theorem source_replace_prefix : parseApp ExactReplace.prefixRust ReplaceGrammar.prefixRust=true := by rfl
theorem source_replace_suffix : parseApp ExactReplace.suffixRust ReplaceGrammar.suffixRust=true := by rfl
#print axioms source_bind
#print axioms source_replace_prefix
#print axioms source_replace_suffix
end RustZeta
