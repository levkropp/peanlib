import QuotReduce
import QuotRead
import TypedTree
namespace RustQuot
open Lean4Lean RustRec RustApp RustCore RustIota RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def quotEnv : VEnv := checkedQuot.getD VEnv.empty

theorem actual_quot_env : checkedQuot=some quotEnv := by
  unfold quotEnv
  cases h : checkedQuot with
  | none => have he:=actual_quot_checked; rw [h] at he; contradiction
  | some _=>rfl

def liftArgs : List VExpr := [b 5,b 4,b 3,b 2,b 1,apps (.const `Quot.mk [u]) [b 5,b 4,b 0]]
def indArgs : List VExpr := [b 4,b 3,b 2,b 1,apps (.const `Quot.mk [u]) [b 4,b 3,b 0]]
def liftSchemaArgs : List VExpr := [b 5,b 4,b 3,b 2,b 1,b 0]
def indSchemaArgs : List VExpr := [b 4,b 3,b 2,b 1,b 0]
def liftCtx := liftPrefix.reverse
def indCtx := indPrefix.reverse

theorem actual_quot_lift_reduce : sourceQuotReduce .lift liftArgs=some liftRhs := by
  simp only [sourceQuotReduce,source_quot_reduce,↓reduceIte]
  decide
theorem actual_quot_ind_reduce : sourceQuotReduce .ind indArgs=some indRhs := by
  simp only [sourceQuotReduce,source_quot_reduce,↓reduceIte]
  decide
theorem quot_wrong_major_reject : sourceQuotReduce .lift [b 5,b 4,b 3,b 2,b 1,b 0]=none := by
  simp only [sourceQuotReduce,source_quot_reduce,↓reduceIte]
  decide
theorem quot_unsaturated_reject : sourceQuotReduce .ind [b 4,b 3,b 2,b 1,apps (.const `Quot.mk [u]) [b 4,b 3]]=none := by
  simp only [sourceQuotReduce,source_quot_reduce,↓reduceIte]
  decide
theorem quot_trailing_args : sourceQuotReduce .lift (liftArgs++[b 7])=some (.app liftRhs (b 7)) := by
  simp only [sourceQuotReduce,source_quot_reduce,↓reduceIte]
  decide

theorem lift_walk : structuralWalk quotEnv 2 liftCtx (liftSchema.type.instL [u,v]) liftSchemaArgs=some liftResult := by decide
theorem ind_walk : structuralWalk quotEnv 1 indCtx (indSchema.type.instL [u]) indSchemaArgs=some indResult := by decide
theorem lift_lhs_beta : betaMany quotEnv 2 liftCtx liftResult 6 (apps (liftSchema.lhs.instL [u,v]) liftSchemaArgs)=some liftLhs := by
  rw [source_beta_many_model]
  decide
theorem lift_rhs_beta : betaMany quotEnv 2 liftCtx liftResult 6 (apps (liftSchema.rhs.instL [u,v]) liftSchemaArgs)=some liftRhs := by
  rw [source_beta_many_model]
  decide
theorem ind_lhs_beta : betaMany quotEnv 1 indCtx indResult 5 (apps (indSchema.lhs.instL [u]) indSchemaArgs)=some indLhs := by
  rw [source_beta_many_model]
  decide
theorem ind_rhs_beta : betaMany quotEnv 1 indCtx indResult 5 (apps (indSchema.rhs.instL [u]) indSchemaArgs)=some indRhs := by
  rw [source_beta_many_model]
  decide

theorem two_params_wf : ∀ l∈[u,v], VLevel.WF 2 l := by
  intro l h
  simp [List.mem_cons] at h
  rcases h with h|h <;> subst l <;> decide

theorem actual_quot_lift_eq : quotEnv.IsDefEq 2 liftCtx liftLhs liftRhs liftResult :=
  checked_quot_schema_open _ _ actual_quot_env (by simp) _ _ _ _ _ _ _
    two_params_wf rfl lift_walk 6 6 lift_lhs_beta lift_rhs_beta

theorem actual_quot_ind_eq : quotEnv.IsDefEq 1 indCtx indLhs indRhs indResult :=
  checked_quot_schema_open _ _ actual_quot_env (by simp) _ _ _ _ _ _ _
    singleton_param_wf rfl ind_walk 5 5 ind_lhs_beta ind_rhs_beta

#print axioms actual_quot_env
#print axioms actual_quot_lift_reduce
#print axioms actual_quot_ind_reduce
#print axioms quot_wrong_major_reject
#print axioms quot_unsaturated_reject
#print axioms quot_trailing_args
#print axioms lift_walk
#print axioms ind_walk
#print axioms lift_lhs_beta
#print axioms lift_rhs_beta
#print axioms ind_lhs_beta
#print axioms ind_rhs_beta
#print axioms actual_quot_lift_eq
#print axioms actual_quot_ind_eq
end RustQuot
