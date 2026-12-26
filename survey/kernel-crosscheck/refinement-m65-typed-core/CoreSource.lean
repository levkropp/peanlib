import AppSource
import ExactCore
import CoreGrammar
namespace RustCore
open RustApp
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem source_irrel : parseApp ExactCore.irrelRust CoreGrammar.irrelRust=true := by rfl
theorem source_prop : parseApp ExactCore.propRust CoreGrammar.propRust=true := by rfl
theorem source_zero : parseApp ExactCore.zeroRust CoreGrammar.zeroRust=true := by rfl
theorem source_sort : parseApp ExactCore.sortRust CoreGrammar.sortRust=true := by rfl
theorem source_type : parseApp ExactCore.typeRust CoreGrammar.typeRust=true := by rfl
theorem source_app : parseApp ExactCore.appRust CoreGrammar.appRust=true := by rfl
theorem source_eta : parseApp ExactCore.etaRust CoreGrammar.etaRust=true := by rfl
theorem source_binding : parseApp ExactCore.bindRust CoreGrammar.bindRust=true := by rfl
theorem source_binding_open : parseApp ExactCore.bindOpenRust CoreGrammar.bindOpenRust=true := by rfl
theorem source_static : parseApp ExactCore.staticRust CoreGrammar.staticRust=true := by rfl
theorem source_unreduced : parseApp ExactCore.unreducedRust CoreGrammar.unreducedRust=true := by rfl
theorem source_reduced : parseApp ExactCore.reducedRust CoreGrammar.reducedRust=true := by rfl
theorem source_core : parseApp ExactCore.coreRust CoreGrammar.coreRust=true := by rfl
theorem source_beta : parseApp ExactCore.betaRust CoreGrammar.betaRust=true := by rfl
theorem source_quick_shapes : parseApp ExactCore.quickShapesRust CoreGrammar.quickShapesRust=true := by rfl
theorem source_may_head : parseApp ExactCore.mayHeadRust CoreGrammar.mayHeadRust=true := by rfl
theorem source_strip_pis : parseApp ExactCore.piStripRust CoreGrammar.piStripRust=true := by rfl
theorem source_type_data : parseApp ExactCore.dataRust CoreGrammar.dataRust=true := by rfl
#print axioms source_quick_shapes
#print axioms source_may_head
#print axioms source_strip_pis
#print axioms source_type_data
#print axioms source_static
#print axioms source_unreduced
#print axioms source_reduced
#print axioms source_core
#print axioms source_beta
#print axioms source_irrel
#print axioms source_prop
#print axioms source_zero
#print axioms source_sort
#print axioms source_type
#print axioms source_app
#print axioms source_eta
#print axioms source_binding
#print axioms source_binding_open
end RustCore
