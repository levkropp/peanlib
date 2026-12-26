import AppSource
import ExactQuot
import QuotGrammar
namespace RustQuot
open RustApp
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem source_quot_reduce : parseApp ExactQuot.reduceQuotRust QuotGrammar.reduceQuotRust=true := by rfl
theorem source_quot_check : parseApp ExactQuot.checkQuotRust QuotGrammar.checkQuotRust=true := by rfl
theorem source_quot_eq_check : parseApp ExactQuot.checkEqRust QuotGrammar.checkEqRust=true := by rfl
#print axioms source_quot_eq_check
#print axioms source_quot_reduce
#print axioms source_quot_check
end RustQuot
