import AppSource
import ExactZeta
import ZetaGrammar
namespace RustZeta
open RustApp
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem source_zeta : parseApp ExactZeta.zetaRust ZetaGrammar.zetaRust=true := by rfl
theorem source_let_type : parseApp ExactZeta.letTypeRust ZetaGrammar.letTypeRust=true := by rfl
#print axioms source_zeta
#print axioms source_let_type
end RustZeta
