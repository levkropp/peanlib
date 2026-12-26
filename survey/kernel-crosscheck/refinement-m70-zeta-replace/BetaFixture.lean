import BetaCheck
import IotaFixture
namespace RustIota
open Lean4Lean RustRec RustCore RustApp IndFixture RustEval RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def modelBetaOnce (env : VEnv) (U : Nat) (Γ : List VExpr) (e : VExpr) : Option (VExpr × VExpr) :=
  match (rawSpine e).1,(rawSpine e).2.reverse with
  | .lam A b,a::rest=>betaHeadCheck env U Γ A b a rest
  | _,_=>none

theorem source_beta_once_model (env : VEnv) (U : Nat) (Γ : List VExpr) (e : VExpr) :
    betaOnce env U Γ e=modelBetaOnce env U Γ e := by
  simp [betaOnce,source_beta,modelBetaOnce]
  cases (rawSpine e).1 <;> cases (rawSpine e).2.reverse <;> rfl

def modelBetaMany (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr) : Nat→VExpr→Option VExpr
  | 0,e=>if infer env U Γ e=some A then some e else none
  | n+1,e=>do
    let (e',ty) ← modelBetaOnce env U Γ e
    if ty=A then modelBetaMany env U Γ A n e' else none

theorem source_beta_many_model (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr) (n : Nat) (e : VExpr) :
    betaMany env U Γ A n e=modelBetaMany env U Γ A n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp only [betaMany,modelBetaMany,source_beta_once_model,ih]

theorem actual_node_beta_checked :
    betaMany (generatedEnv treeSpec) 1 (ruleCtx treeSpec treeNode) (expectedType treeSpec treeNode) 4
      (apps ((ruleRhs treeSpec 1 treeNode).instL [.param 0]) nodeRuleArgs)
      =some (ruleBody treeSpec 1 treeNode) := by
  rw [source_beta_many_model]
  decide

theorem actual_leaf_beta_checked :
    betaMany (generatedEnv treeSpec) 1 (ruleCtx treeSpec treeLeaf) (expectedType treeSpec treeLeaf) 3
      (apps ((ruleRhs treeSpec 0 treeLeaf).instL [.param 0]) leafRuleArgs)
      =some (ruleBody treeSpec 0 treeLeaf) := by
  rw [source_beta_many_model]
  decide

#print axioms source_beta_once_model
#print axioms source_beta_many_model
#print axioms actual_node_beta_checked
#print axioms actual_leaf_beta_checked
end RustIota
