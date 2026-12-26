import AppSource
import ExactSame
import SameGrammar
namespace RustSame
open RustApp
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem source_key : parseApp ExactSame.keyRust SameGrammar.keyRust=true := by rfl
theorem source_closure_key : parseApp ExactSame.closureRust SameGrammar.closureRust=true := by rfl
theorem source_same_term : parseApp ExactSame.termRust SameGrammar.termRust=true := by rfl
theorem source_same_at : parseApp ExactSame.atRust SameGrammar.atRust=true := by rfl
theorem source_same_parts : parseApp ExactSame.partsRust SameGrammar.partsRust=true := by rfl
theorem source_places : parseApp ExactSame.placesRust SameGrammar.placesRust=true := by rfl
theorem source_same_under : parseApp ExactSame.underRust SameGrammar.underRust=true := by rfl
theorem source_resolve : parseApp ExactSame.resolveRust SameGrammar.resolveRust=true := by rfl
theorem source_fixed : parseApp ExactSame.fixedRust SameGrammar.fixedRust=true := by rfl
theorem source_pair : parseApp ExactSame.pairRust SameGrammar.pairRust=true := by rfl
theorem source_defeq : parseApp ExactSame.defeqRust SameGrammar.defeqRust=true := by rfl
theorem source_before : parseApp ExactSame.beforeRust SameGrammar.beforeRust=true := by rfl
theorem source_miss : parseApp ExactSame.missRust SameGrammar.missRust=true := by rfl
theorem source_quick : parseApp ExactSame.quickRust SameGrammar.quickRust=true := by rfl
theorem source_pair_hash : parseApp ExactSame.pairHashRust SameGrammar.pairHashRust=true := by rfl
#print axioms source_pair
#print axioms source_defeq
#print axioms source_before
#print axioms source_miss
#print axioms source_quick
#print axioms source_pair_hash
#print axioms source_key
#print axioms source_closure_key
#print axioms source_same_term
#print axioms source_same_at
#print axioms source_same_parts
#print axioms source_places
#print axioms source_same_under
#print axioms source_resolve
#print axioms source_fixed
end RustSame
