import AppSource
import ExactMap
import MapGrammar
namespace RustMemo
open RustApp
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
theorem source_home : parseApp ExactMap.homeRust MapGrammar.homeRust=true := by rfl
theorem source_get : parseApp ExactMap.getRust MapGrammar.getRust=true := by rfl
theorem source_insert : parseApp ExactMap.insertRust MapGrammar.insertRust=true := by rfl
theorem source_note : parseApp ExactMap.noteRust MapGrammar.noteRust=true := by rfl
theorem source_clear : parseApp ExactMap.clearRust MapGrammar.clearRust=true := by rfl
theorem source_empty : parseApp ExactMap.emptyRust MapGrammar.emptyRust=true := by rfl
theorem source_grow : parseApp ExactMap.growRust MapGrammar.growRust=true := by rfl
theorem source_reset : parseApp ExactMap.resetRust MapGrammar.resetRust=true := by rfl
theorem source_tracks : parseApp ExactMap.tracksRust MapGrammar.tracksRust=true := by rfl
theorem source_triple : parseApp ExactMap.tripleRust MapGrammar.tripleRust=true := by rfl
#print axioms source_triple
#print axioms source_home
#print axioms source_get
#print axioms source_insert
#print axioms source_note
#print axioms source_clear
#print axioms source_empty
#print axioms source_grow
#print axioms source_reset
#print axioms source_tracks
end RustMemo
