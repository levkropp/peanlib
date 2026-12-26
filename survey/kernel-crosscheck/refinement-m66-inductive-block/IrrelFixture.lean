import TypedCongruence
import SameFixture
namespace RustCore
open Lean4Lean RustApp RustSame RustTypedReadback RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem original_proofs_differ : readSame secondValue idProof=false := fixture_hash_collision_not_same
theorem original_irrel_computes : sourceIrrel firstEnv 0 [] idType secondValue idProof=true := by
  simp only [sourceIrrel,source_irrel,source_prop,source_zero,source_sort,source_type,Bool.and_self,↓reduceIte]
  decide
theorem original_irrel_typed :
    firstEnv.IsDefEq 0 [] secondValue idProof idType :=
  source_irrel_sound _ _ _ _ _ _ original_irrel_computes

theorem original_irrel_inferred_types :
    infer firstEnv 0 [] secondValue=some idType ∧ infer firstEnv 0 [] idProof=some idType := by decide

theorem original_enhanced_core :
    enhancedCore firstEnv 0 [] idType secondValue idProof=true := by
  simp [enhancedCore,original_irrel_computes]

/-- No source closure hash can justify these equal terms by identity,
but independently checked proof irrelevance does justify the different
actual stock-source theorem bodies. Then a real full-key memo insertion
and reversed pair query preserve that exact typed judgment. -/
def coreState : EqState := EqState.empty 4
def ckey1 : KeyState := keyWrite {KeyState.empty with candidates:=[(7,1)]} 1 1
def ckey3 : KeyState := keyWrite {ckey1 with candidates:=ckey1.candidates++[(7,3)]} 3 3

theorem original_third_key :
    keyStep proofDb ckey1 3 true 7=some (3,ckey3) := by
  simp only [keyStep,source_key,source_closure_key,Bool.and_self,↓reduceIte]
  change (if isClosure idProof then some (closureMiss proofDb ckey1 3 idProof 7) else none)=some (3,ckey3)
  have hcl : isClosure idProof=true := rfl
  rw [hcl]
  change some (closureMiss proofDb ckey1 3 idProof 7)=some (3,ckey3)
  unfold closureMiss
  rw [show ckey1.candidates=[(7,1)] from rfl,fixture_wrong_hash_pair_candidate_reject]
  rfl

#print axioms original_proofs_differ
#print axioms original_irrel_computes
#print axioms original_irrel_typed
#print axioms original_irrel_inferred_types
#print axioms original_enhanced_core
#print axioms original_third_key
end RustCore
