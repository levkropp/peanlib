import OrderedGen
import GeneratedFixture
namespace RustRec
open Lean4Lean
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem actual_tree_ordered_accept : (checkedOrdinaryTyping treeSpec).isSome=true := by decide

theorem actual_tree_ordered_environment :
    ∃ env,checkedOrdinaryTyping treeSpec=some env ∧ env.Ordered := by
  cases he : checkedOrdinaryTyping treeSpec with
  | none => have h := actual_tree_ordered_accept
            rw [he] at h
            contradiction
  | some env =>
    exact ⟨env,rfl,checked_ordinary_typing_ordered _ _ he⟩

#print axioms actual_tree_ordered_accept
#print axioms actual_tree_ordered_environment
end RustRec
