import RulePreserve
namespace RustRec
open Lean4Lean RustApp RustInd RestrictedDependent IndFixture
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def treeSpec : SimpleSig := ⟨`TinyInd.Tree,`TinyInd.Tree.rec,`u,
  [⟨`TinyInd.Tree.leaf,0⟩,⟨`TinyInd.Tree.node,1⟩]⟩
def treeLeaf : SimpleCtor := ⟨`TinyInd.Tree.leaf,0⟩
def treeNode : SimpleCtor := ⟨`TinyInd.Tree.node,1⟩

theorem tree_generated_ind : genInd treeSpec=actualInd := by decide
theorem tree_generated_leaf : genCtor treeSpec 0 treeLeaf=actualLeaf := by decide
theorem tree_generated_node : genCtor treeSpec 1 treeNode=actualNode := by decide
theorem tree_generated_rec : genRec treeSpec=actualRec := by decide

theorem tree_generated_block : genBlock treeSpec=expectedBlock := by
  change ⟨[genInd treeSpec],[genCtor treeSpec 0 treeLeaf,genCtor treeSpec 1 treeNode],[genRec treeSpec]⟩=expectedBlock
  rw [tree_generated_ind,tree_generated_leaf,tree_generated_node,tree_generated_rec]
  rfl

theorem tree_leaf_preserves : sourceRulePreserves treeSpec 0 treeLeaf=true := by
  simp only [sourceRulePreserves,source_check,source_preserve,Bool.and_self,↓reduceIte]
  decide

theorem tree_node_preserves : sourceRulePreserves treeSpec 1 treeNode=true := by
  simp only [sourceRulePreserves,source_check,source_preserve,Bool.and_self,↓reduceIte]
  decide

theorem tree_all_preserves : sourceAllPreserve treeSpec=true := by
  change (sourceRulePreserves treeSpec 0 treeLeaf && sourceRulePreserves treeSpec 1 treeNode)=true
  rw [tree_leaf_preserves,tree_node_preserves]
  rfl

theorem tree_checked_simple : sourceCheckedSimple treeSpec=some expectedBlock := by
  unfold sourceCheckedSimple
  have hn : (allNames treeSpec).Nodup := by decide
  simp [hn,tree_all_preserves,sourceSimpleGen,source_run,source_fields,source_infos_A,source_infos_B1,
    source_infos_B2,source_rules,source_declare,tree_generated_block]

theorem actual_tree_generated_and_read_back :
    sourceCheckedSimple treeSpec=readIndBlock indRows := by
  rw [tree_checked_simple,actual_block_decode]

theorem tree_leaf_typed_preserves :
    (generatedEnv treeSpec).HasType 1 (ruleCtx treeSpec treeLeaf) (lhsBody treeSpec treeLeaf) (expectedType treeSpec treeLeaf) ∧
    (generatedEnv treeSpec).HasType 1 (ruleCtx treeSpec treeLeaf) (ruleBody treeSpec 0 treeLeaf) (expectedType treeSpec treeLeaf) :=
  source_rule_preserves_sound _ _ _ tree_leaf_preserves

theorem tree_node_typed_preserves :
    (generatedEnv treeSpec).HasType 1 (ruleCtx treeSpec treeNode) (lhsBody treeSpec treeNode) (expectedType treeSpec treeNode) ∧
    (generatedEnv treeSpec).HasType 1 (ruleCtx treeSpec treeNode) (ruleBody treeSpec 1 treeNode) (expectedType treeSpec treeNode) :=
  source_rule_preserves_sound _ _ _ tree_node_preserves

#print axioms tree_generated_ind
#print axioms tree_generated_leaf
#print axioms tree_generated_node
#print axioms tree_generated_rec
#print axioms tree_generated_block
#print axioms tree_leaf_preserves
#print axioms tree_node_preserves
#print axioms tree_all_preserves
#print axioms tree_checked_simple
#print axioms actual_tree_generated_and_read_back
#print axioms tree_leaf_typed_preserves
#print axioms tree_node_typed_preserves
end RustRec
