import IndBlockFixture
import Positivity
import Partition
namespace IndFixture
open Lean4Lean RustInd RustApp RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def tree : VExpr := .const `TinyInd.Tree []
def leaf : VExpr := .const `TinyInd.Tree.leaf []
def node : VExpr := .const `TinyInd.Tree.node []
def recursor : VExpr := .const `TinyInd.Tree.rec [.param 0]
def treeSig : IndSig := ⟨tree,[],0⟩
def treeNames : List Name := [`TinyInd.Tree]

theorem actual_tree_field_positive : sourcePositive treeNames treeSig tree=true := by
  simp only [sourcePositive,source_positive,source_valid_app,source_valid_any,source_occ,source_names,RustInd.source_pi,Bool.and_self,↓reduceIte]
  decide
theorem actual_tree_positive_judgment : StrictPositive treeNames treeSig tree :=
  source_positive_sound _ _ _ actual_tree_field_positive
theorem recursive_negative_reject : sourcePositive treeNames treeSig (.forallE tree tree)=false := by
  simp only [sourcePositive,source_positive,source_valid_app,source_valid_any,source_occ,source_names,RustInd.source_pi,Bool.and_self,↓reduceIte]
  decide
theorem recursive_function_positive : sourcePositive treeNames treeSig (.forallE (.sort .zero) tree)=true := by
  simp only [sourcePositive,source_positive,source_valid_app,source_valid_any,source_occ,source_names,RustInd.source_pi,Bool.and_self,↓reduceIte]
  decide

theorem actual_partition : sourcePartition [actualInd] [actualLeaf,actualNode]=some [(actualInd,[actualLeaf,actualNode])] := by
  simp only [sourcePartition,source_block,↓reduceIte]
  rfl

theorem duplicate_ctor_reject : sourcePartition [{actualInd with ctors := [`TinyInd.Tree.leaf,`TinyInd.Tree.leaf]}] [actualLeaf,actualNode]=none := by
  simp only [sourcePartition,source_block,↓reduceIte]
  rfl
theorem missing_ctor_reject : sourcePartition [actualInd] [actualLeaf]=none := by
  simp only [sourcePartition,source_block,↓reduceIte]
  rfl
theorem unassigned_ctor_reject : sourcePartition [{actualInd with ctors := [`TinyInd.Tree.leaf]}] [actualLeaf,actualNode]=none := by
  simp only [sourcePartition,source_block,↓reduceIte]
  rfl

def blockConstants : List Constant := [.ind actualInd,.ctor actualLeaf,.ctor actualNode,.recursor actualRec]
theorem actual_block_self_match : sourceSameBlock blockConstants blockConstants=true := by
  simp [sourceSameBlock,source_same_block,source_same_const,source_same_cval,blockConstants,same_constant_exact]
theorem changed_rec_rule_reject :
    sourceSameBlock blockConstants [.ind actualInd,.ctor actualLeaf,.ctor actualNode,.recursor {actualRec with numMinors:=3}]=false := by
  simp [sourceSameBlock,source_same_block,source_same_const,source_same_cval,blockConstants,same_constant_exact,actualRec]
theorem missing_rec_reject :
    sourceSameBlock blockConstants [.ind actualInd,.ctor actualLeaf,.ctor actualNode]=false := by
  simp [sourceSameBlock,source_same_block,source_same_const,source_same_cval,blockConstants,same_constant_exact,
    actualInd,actualLeaf,actualNode,actualRec,Constant.name]

/-- Independently written ordinary single-recursive-field eliminator shape,
with precise de Bruijn motive/minor/major binding. This is not a general
inductive generator proof or assumption of consistency. -/
def motiveTy : VExpr := .forallE tree (.sort (.param 0))
def leafMinor : VExpr := .app (.bvar 0) leaf
def nodeMinor : VExpr := .forallE tree
  (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app node (.bvar 1))))
def recType : VExpr := .forallE motiveTy (.forallE leafMinor (.forallE nodeMinor
  (.forallE tree (.app (.bvar 3) (.bvar 0)))))
def leafRuleType : VExpr := .forallE motiveTy (.forallE leafMinor (.forallE nodeMinor
  (.app (.bvar 2) leaf)))
def nodeRuleType : VExpr := .forallE motiveTy (.forallE leafMinor (.forallE nodeMinor
  (.forallE tree (.app (.bvar 3) (.app node (.bvar 0))))))
def leafRhs : VExpr := .lam motiveTy (.lam leafMinor (.lam nodeMinor (.bvar 1)))
def nodeRhs : VExpr := .lam motiveTy (.lam leafMinor (.lam nodeMinor (.lam tree
  (.app (.app (.bvar 1) (.bvar 0)) (.app (.app (.app (.app recursor (.bvar 3))
    (.bvar 2)) (.bvar 1)) (.bvar 0))))))

theorem actual_rec_type_exact : actualRec.cval.ty=recType := rfl
theorem actual_rule_rhs_exact :
    actualRec.rules.map Rule.rhs=[leafRhs,nodeRhs] := rfl

def declarationEnv : VEnv := ⟨fun n=>
  if n=`TinyInd.Tree then some ⟨0,actualInd.cval.ty⟩
  else if n=`TinyInd.Tree.leaf then some ⟨0,actualLeaf.cval.ty⟩
  else if n=`TinyInd.Tree.node then some ⟨0,actualNode.cval.ty⟩
  else if n=`TinyInd.Tree.rec then some ⟨1,actualRec.cval.ty⟩
  else none,fun _=>False⟩

theorem actual_leaf_rule_infer : infer declarationEnv 1 [] leafRhs=some leafRuleType := by decide
theorem actual_node_rule_infer : infer declarationEnv 1 [] nodeRhs=some nodeRuleType := by decide
theorem actual_leaf_rule_typed : declarationEnv.HasType 1 [] leafRhs leafRuleType := infer_sound actual_leaf_rule_infer
theorem actual_node_rule_typed : declarationEnv.HasType 1 [] nodeRhs nodeRuleType := infer_sound actual_node_rule_infer

#print axioms actual_tree_field_positive
#print axioms actual_tree_positive_judgment
#print axioms recursive_negative_reject
#print axioms recursive_function_positive
#print axioms actual_partition
#print axioms duplicate_ctor_reject
#print axioms missing_ctor_reject
#print axioms unassigned_ctor_reject
#print axioms actual_block_self_match
#print axioms changed_rec_rule_reject
#print axioms missing_rec_reject
#print axioms actual_rec_type_exact
#print axioms actual_rule_rhs_exact
#print axioms actual_leaf_rule_infer
#print axioms actual_node_rule_infer
#print axioms actual_leaf_rule_typed
#print axioms actual_node_rule_typed
end IndFixture
