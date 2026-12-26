import IotaBeta
import GeneratedFixture
namespace RustIota
open Lean4Lean RustRec RustCore RustApp IndFixture
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def nodeArgs : List VExpr := [.bvar 3,.bvar 2,.bvar 1,.app node (.bvar 0)]
def nodeRuleArgs : List VExpr := [.bvar 3,.bvar 2,.bvar 1,.bvar 0]
def nodePlan : IotaPlan := ⟨1,treeNode,[.bvar 3,.bvar 2,.bvar 1],[.bvar 0],[]⟩
def leafArgs : List VExpr := [.bvar 2,.bvar 1,.bvar 0,leaf]
def leafRuleArgs : List VExpr := [.bvar 2,.bvar 1,.bvar 0]
def leafPlan : IotaPlan := ⟨0,treeLeaf,[.bvar 2,.bvar 1,.bvar 0],[],[]⟩

theorem actual_node_plan : selectPlan treeSpec nodeArgs=some nodePlan := by decide
theorem actual_leaf_plan : selectPlan treeSpec leafArgs=some leafPlan := by decide

theorem actual_node_iota : sourceOrdinaryIota treeSpec [.param 0] nodeArgs=
    some (apps ((ruleRhs treeSpec 1 treeNode).instL [.param 0]) nodeRuleArgs) := by
  simp only [sourceOrdinaryIota,source_reduce_A,source_reduce_B,source_first,source_major,source_rule_index,Bool.and_self,↓reduceIte]
  rw [actual_node_plan]
  rfl
theorem actual_leaf_iota : sourceOrdinaryIota treeSpec [.param 0] leafArgs=
    some (apps ((ruleRhs treeSpec 0 treeLeaf).instL [.param 0]) leafRuleArgs) := by
  simp only [sourceOrdinaryIota,source_reduce_A,source_reduce_B,source_first,source_major,source_rule_index,Bool.and_self,↓reduceIte]
  rw [actual_leaf_plan]
  rfl

theorem actual_node_bulk_beta : sourceBulkBeta ((ruleRhs treeSpec 1 treeNode).instL [.param 0]) .id nodeRuleArgs=
    some (ruleBody treeSpec 1 treeNode) := by
  simp only [sourceBulkBeta,source_beta,↓reduceIte]
  decide
theorem actual_leaf_bulk_beta : sourceBulkBeta ((ruleRhs treeSpec 0 treeLeaf).instL [.param 0]) .id leafRuleArgs=
    some (ruleBody treeSpec 0 treeLeaf) := by
  simp only [sourceBulkBeta,source_beta,↓reduceIte]
  decide

theorem missing_major_reject : selectPlan treeSpec [.bvar 2,.bvar 1,.bvar 0]=none := by decide
theorem unsaturated_ctor_reject : selectPlan treeSpec [.bvar 3,.bvar 2,.bvar 1,node]=none := by decide
theorem wrong_universe_reject : sourceOrdinaryIota treeSpec [] nodeArgs=none := by
  simp only [sourceOrdinaryIota,source_reduce_A,source_reduce_B,source_first,source_major,source_rule_index,Bool.and_self,↓reduceIte]
  rfl
theorem leftover_preserved : (selectPlan treeSpec (nodeArgs++[.bvar 9])).map IotaPlan.tail=some [.bvar 9] := by decide

/-- Exact source ordinary major/LHS and final post-beta expression both
carry the independently checked rule's dependent target type. -/
theorem actual_node_final_typed :
    (generatedEnv treeSpec).HasType 1 (ruleCtx treeSpec treeNode)
      (apps (.const treeSpec.recName [.param 0]) nodeArgs) (expectedType treeSpec treeNode) ∧
    (generatedEnv treeSpec).HasType 1 (ruleCtx treeSpec treeNode)
      (ruleBody treeSpec 1 treeNode) (expectedType treeSpec treeNode) :=
  tree_node_typed_preserves

theorem actual_leaf_final_typed :
    (generatedEnv treeSpec).HasType 1 (ruleCtx treeSpec treeLeaf)
      (apps (.const treeSpec.recName [.param 0]) leafArgs) (expectedType treeSpec treeLeaf) ∧
    (generatedEnv treeSpec).HasType 1 (ruleCtx treeSpec treeLeaf)
      (ruleBody treeSpec 0 treeLeaf) (expectedType treeSpec treeLeaf) :=
  tree_leaf_typed_preserves

#print axioms actual_node_plan
#print axioms actual_leaf_plan
#print axioms actual_node_iota
#print axioms actual_leaf_iota
#print axioms actual_node_bulk_beta
#print axioms actual_leaf_bulk_beta
#print axioms missing_major_reject
#print axioms unsaturated_ctor_reject
#print axioms wrong_universe_reject
#print axioms leftover_preserved
#print axioms actual_node_final_typed
#print axioms actual_leaf_final_typed
end RustIota
