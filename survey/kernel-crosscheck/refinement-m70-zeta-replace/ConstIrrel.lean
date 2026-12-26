import ProofIrrel
import ChainFinal
namespace RustCore
open Lean4Lean RestrictedDependent RustApp RustSame RustTypedReadback
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
/-- Source path class for distinct monomorphic Const theorem proofs with
exact original declared Pi types. Consequently quick_shapes None, no
Bool.true shortcut, no whnf head reduction, reduced calls proof_irrel,
and statically_not_proof's type_of_data on Pi returns false. The native
raw declaration/readback correspondence is a separate requirement. -/
def isPiType : VExpr→Bool
  | .forallE ..=>true
  | _=>false
def constPiPath (env : VEnv) (t s : VExpr) : Bool :=
  match t,s with
  | .const a [],.const b [] =>
    if a=b || b=`Bool.true then false else
    match env.constants a,env.constants b with
    | some x,some y=>isPiType x.type && isPiType y.type
    | _,_=>false
  | _,_=>false

def inferIrrel (env : VEnv) (U : Nat) (Γ : List VExpr) (A t s : VExpr) : Bool :=
  match infer env U Γ t,infer env U Γ s,infer env U Γ A with
  | some p,some q,some (.sort l)=>decide (p=A ∧ q=A ∧ l.WF U) && normalZero l
  | _,_,_=>false

theorem infer_irrel_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (A t s : VExpr)
    (h : inferIrrel env U Γ A t s=true) : env.IsDefEq U Γ t s A := by
  unfold inferIrrel at h
  split at h
  · rename_i p q l hp hq hl
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hpt,hqt,hwf⟩,hz⟩ := h
    exact .proofIrrel (is_prop_sound _ _ _ _ _ (infer_sound hl) hwf hz)
      (hpt ▸ infer_sound hp) (hqt ▸ infer_sound hq)
  · cases h

def sourceConstIrrel (env : VEnv) (U : Nat) (Γ : List VExpr) (A t s : VExpr) : Bool :=
  if parseApp ExactCore.coreRust CoreGrammar.coreRust &&
    parseApp ExactCore.quickShapesRust CoreGrammar.quickShapesRust &&
    parseApp ExactCore.mayHeadRust CoreGrammar.mayHeadRust &&
    parseApp ExactCore.unreducedRust CoreGrammar.unreducedRust &&
    parseApp ExactCore.reducedRust CoreGrammar.reducedRust &&
    parseApp ExactCore.irrelRust CoreGrammar.irrelRust &&
    parseApp ExactCore.staticRust CoreGrammar.staticRust &&
    parseApp ExactCore.piStripRust CoreGrammar.piStripRust &&
    parseApp ExactCore.dataRust CoreGrammar.dataRust then
    constPiPath env t s && inferIrrel env U Γ A t s
  else false

theorem source_const_irrel_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (A t s : VExpr)
    (h : sourceConstIrrel env U Γ A t s=true) : env.IsDefEq U Γ t s A := by
  simp only [sourceConstIrrel,source_core,source_quick_shapes,source_may_head,source_unreduced,
    source_reduced,source_irrel,source_static,source_strip_pis,source_type_data,Bool.and_self,
    ↓reduceIte,Bool.and_eq_true] at h
  exact infer_irrel_sound _ _ _ _ _ _ h.2

def originalConstFirst : VExpr := .const `TinyChain.first []
def originalConstSecond : VExpr := .const `TinyChain.second []
theorem original_const_pi_path :
    constPiPath secondEnv originalConstFirst originalConstSecond=true := by decide
theorem original_const_irrel_infer :
    inferIrrel secondEnv 0 [] idType originalConstFirst originalConstSecond=true := by decide

theorem original_const_irrel_accept :
    sourceConstIrrel secondEnv 0 [] idType originalConstFirst originalConstSecond=true := by
  simp only [sourceConstIrrel,source_core,source_quick_shapes,source_may_head,source_unreduced,
    source_reduced,source_irrel,source_static,source_strip_pis,source_type_data,Bool.and_self,
    ↓reduceIte,original_const_pi_path,original_const_irrel_infer]

theorem original_const_irrel_typed :
    secondEnv.IsDefEq 0 [] originalConstFirst originalConstSecond idType :=
  source_const_irrel_sound _ _ _ _ _ _ original_const_irrel_accept

#print axioms infer_irrel_sound
#print axioms source_const_irrel_sound
#print axioms original_const_pi_path
#print axioms original_const_irrel_infer
#print axioms original_const_irrel_accept
#print axioms original_const_irrel_typed
end RustCore
