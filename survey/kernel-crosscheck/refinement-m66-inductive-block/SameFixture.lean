import KeyAcceptance
import AppFixture
namespace RustSame
open Lean4Lean RustTypedReadback RestrictedDependent RustApp RustMemo
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def proofDb : Readback :=
  fun i=>if i=1 || i=2 then some secondValue else if i=3 then some idProof else none
def s0 : EqState := EqState.empty 4
def k1 : KeyState := keyWrite {KeyState.empty with candidates:=[(7,1)]} 1 1
def k2 : KeyState := keyWrite k1 2 1
def s2 : EqState := {s0 with keys:=k2}

theorem fixture_original_same : readSame secondValue secondValue=true := (read_same_exact _ _).mpr rfl
theorem fixture_hash_collision_not_same : readSame secondValue idProof=false := by
  simp only [readSame,source_same_term,source_same_parts,source_same_at,source_same_under,Bool.and_self,↓reduceIte]
  rfl

theorem fixture_first_key : keyStep proofDb KeyState.empty 1 true 7=some (1,k1) := by
  simp only [keyStep,source_key,source_closure_key,Bool.and_self,↓reduceIte]
  rfl
theorem fixture_second_key : keyStep proofDb k1 2 true 7=some (1,k2) := by
  simp only [keyStep,source_key,source_closure_key,Bool.and_self,↓reduceIte]
  rfl

theorem fixture_equal_key_defeq : defeqStep proofDb readSame s0 16777216 1 2 true true 7 7=some s2 := by
  exact source_key_branch_accept proofDb readSame s0 k1 k2 16777216 1 2 1 true true 7 7
    (by decide) fixture_first_key fixture_second_key

theorem fixture_same_original_typed :
    firstEnv.IsDefEq 0 [] secondValue secondValue idType := by
  have r : EqReach proofDb firstEnv 0 [] idType readSame s0 := .empty _
  exact (structural_reachable_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r rfl rfl actual_second_typed fixture_equal_key_defeq).1

theorem fixture_wrong_hash_pair_candidate_reject :
    findCandidate proofDb 3 idProof 7 [(7,1)]=none := by
  have hn : readSame idProof secondValue=false := by
    simp only [readSame,source_same_term,source_same_parts,source_same_at,source_same_under,Bool.and_self,↓reduceIte]
    rfl
  simp [findCandidate,proofDb,hn]
#print axioms fixture_original_same
#print axioms fixture_hash_collision_not_same
#print axioms fixture_first_key
#print axioms fixture_second_key
#print axioms fixture_equal_key_defeq
#print axioms fixture_same_original_typed
#print axioms fixture_wrong_hash_pair_candidate_reject
end RustSame
