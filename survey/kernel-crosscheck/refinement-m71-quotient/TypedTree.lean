import IotaTypedSchema
import OrderedFixture
namespace RustIota
open Lean4Lean RustRec RustCore RustApp RestrictedDependent IndFixture
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def typedTreeEnv : VEnv := (checkedOrdinaryTyping treeSpec).getD VEnv.empty

theorem typed_tree_env : checkedOrdinaryTyping treeSpec=some typedTreeEnv := by
  unfold typedTreeEnv
  cases h : checkedOrdinaryTyping treeSpec with
  | none => have hk:=actual_tree_ordered_accept; rw [h] at hk; contradiction
  | some e => rfl

theorem node_walk : structuralWalk typedTreeEnv 1 (ruleCtx treeSpec treeNode) ((ruleType treeSpec treeNode).instL [.param 0]) nodeRuleArgs=some (expectedType treeSpec treeNode) := by decide
theorem leaf_walk : structuralWalk typedTreeEnv 1 (ruleCtx treeSpec treeLeaf) ((ruleType treeSpec treeLeaf).instL [.param 0]) leafRuleArgs=some (expectedType treeSpec treeLeaf) := by decide

theorem node_lhs_check :
    betaMany typedTreeEnv 1 (ruleCtx treeSpec treeNode) (expectedType treeSpec treeNode) 4
      (apps ((wrapLam (prefixTypes treeSpec++selfFields treeSpec treeNode.arity) (lhsBody treeSpec treeNode)).instL [.param 0]) nodeRuleArgs)=some (lhsBody treeSpec treeNode) := by
  rw [source_beta_many_model]
  decide
theorem leaf_lhs_check :
    betaMany typedTreeEnv 1 (ruleCtx treeSpec treeLeaf) (expectedType treeSpec treeLeaf) 3
      (apps ((wrapLam (prefixTypes treeSpec++selfFields treeSpec treeLeaf.arity) (lhsBody treeSpec treeLeaf)).instL [.param 0]) leafRuleArgs)=some (lhsBody treeSpec treeLeaf) := by
  rw [source_beta_many_model]
  decide

theorem node_rhs_check :
    betaMany typedTreeEnv 1 (ruleCtx treeSpec treeNode) (expectedType treeSpec treeNode) 4
      (apps ((ruleRhs treeSpec 1 treeNode).instL [.param 0]) nodeRuleArgs)=some (ruleBody treeSpec 1 treeNode) := by
  rw [source_beta_many_model]
  decide
theorem leaf_rhs_check :
    betaMany typedTreeEnv 1 (ruleCtx treeSpec treeLeaf) (expectedType treeSpec treeLeaf) 3
      (apps ((ruleRhs treeSpec 0 treeLeaf).instL [.param 0]) leafRuleArgs)=some (ruleBody treeSpec 0 treeLeaf) := by
  rw [source_beta_many_model]
  decide

theorem singleton_param_wf : ∀ l∈([.param 0] : List VLevel),l.WF 1 := by
  intro l h
  have h' : l=VLevel.param 0 := by simpa using h
  subst l
  decide

theorem actual_node_iota_typed_eq :
    typedTreeEnv.IsDefEq 1 (ruleCtx treeSpec treeNode)
      (apps (.const treeSpec.recName [.param 0]) nodeArgs)
      (ruleBody treeSpec 1 treeNode) (expectedType treeSpec treeNode) := by
  have hc : (treeNode,1)∈treeSpec.ctors.zipIdx := by decide
  exact ordered_iota_open _ _ _ _ typed_tree_env hc _ _ _ _ _ _ _
    singleton_param_wf rfl node_walk 4 4 node_lhs_check node_rhs_check

theorem actual_leaf_iota_typed_eq :
    typedTreeEnv.IsDefEq 1 (ruleCtx treeSpec treeLeaf)
      (apps (.const treeSpec.recName [.param 0]) leafArgs)
      (ruleBody treeSpec 0 treeLeaf) (expectedType treeSpec treeLeaf) := by
  have hc : (treeLeaf,0)∈treeSpec.ctors.zipIdx := by decide
  exact ordered_iota_open _ _ _ _ typed_tree_env hc _ _ _ _ _ _ _
    singleton_param_wf rfl leaf_walk 3 3 leaf_lhs_check leaf_rhs_check

#print axioms singleton_param_wf
#print axioms actual_node_iota_typed_eq
#print axioms actual_leaf_iota_typed_eq
#print axioms typed_tree_env
#print axioms node_walk
#print axioms leaf_walk
#print axioms node_lhs_check
#print axioms leaf_lhs_check
#print axioms node_rhs_check
#print axioms leaf_rhs_check
end RustIota
