import AppSource
import ExactIota
import IotaGrammar
namespace RustIota
open RustApp
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem source_first : parseApp ExactIota.firstRust IotaGrammar.firstRust=true := by rfl
theorem source_major : parseApp ExactIota.majorRust IotaGrammar.majorRust=true := by rfl
theorem source_reduce_A : parseApp ExactIota.reduceARust IotaGrammar.reduceARust=true := by rfl
theorem source_reduce_B : parseApp ExactIota.reduceBRust IotaGrammar.reduceBRust=true := by rfl
theorem source_rule_index : parseApp ExactIota.indexRust IotaGrammar.indexRust=true := by rfl
theorem source_rec_dispatch : parseApp ExactIota.recRust IotaGrammar.recRust=true := by rfl
#print axioms source_first
#print axioms source_major
#print axioms source_reduce_A
#print axioms source_reduce_B
#print axioms source_rule_index
#print axioms source_rec_dispatch
end RustIota
