import IrrelFixture
import EvalMapStep
namespace RustCore
open Lean4Lean RustSame RustMemo RustApp RustTypedReadback RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem source_core_branch_accept (db : Readback) (core : VExpr→VExpr→Bool)
    (s : EqState) (s1 s2 : KeyState) (most t u kt ku : Nat) (bt bu : Bool) (ht hu : UInt64)
    (e f : VExpr) (m : EqPhysical)
    (ne : t≠u) (keyNe : kt≠ku)
    (a : keyStep db s.keys t bt ht=some (kt,s1))
    (b : keyStep db s1 u bu hu=some (ku,s2))
    (miss : sourceGet s.memo.bits s.memo.table pairHash (pair kt ku)=none)
    (he : db t=some e) (hf : db u=some f) (hcore : core e f=true)
    (insert : sourceInsert pairHash most s.memo (pair kt ku) ()=some m) :
    defeqStep db core s most t u bt bu ht hu=some ⟨s2,m⟩ := by
  simp only [defeqStep,source_defeq,source_before,source_miss,Bool.and_self,↓reduceIte,ne]
  rw [a]
  change ((keyStep db s1 u bu hu).bind fun (ku,s2)=>afterKeys db core {s with keys:=s2} most t u kt ku)=some ⟨s2,m⟩
  rw [b]
  change afterKeys db core {s with keys:=s2} most t u kt ku=some ⟨s2,m⟩
  simp only [afterKeys,keyNe,↓reduceIte,miss,Option.isSome_none]
  simp [coreMiss,he,hf,hcore,insert]

def eqKey : Nat × Nat := pair 1 3
def m0 : EqPhysical := coreState.memo
def m1 : EqPhysical :=
  putSlot m0 (home m0.bits (pairHash eqKey)) ⟨pairHash eqKey,eqKey,()⟩

theorem original_memo_miss : sourceGet m0.bits m0.table pairHash eqKey=none := by
  simp only [sourceGet,source_get,source_home,Bool.and_self,↓reduceIte]
  rfl

theorem original_memo_insert : sourceInsert pairHash 16777216 m0 eqKey ()=some m1 := by
  simp only [sourceInsert,m0,coreState,EqState.empty,MapState.empty]
  change sourceInsertNoGrow pairHash m0 eqKey ()=some m1
  simp only [sourceInsertNoGrow,source_insert,source_note,Bool.and_self,↓reduceIte]
  rfl

theorem original_memo_hit : sourceGet m1.bits m1.table pairHash eqKey=some () := by
  simp only [sourceGet,source_get,source_home,Bool.and_self,↓reduceIte]
  rfl

def enhancedState : EqState := ⟨ckey3,m1⟩
theorem original_irrel_core_path :
    defeqStep proofDb (enhancedCore firstEnv 0 [] idType) coreState 16777216 1 3 true true 7 7=some enhancedState := by
  exact source_core_branch_accept proofDb (enhancedCore firstEnv 0 [] idType) coreState ckey1 ckey3
    16777216 1 3 1 3 true true 7 7 secondValue idProof m1 (by decide) (by decide)
    fixture_first_key original_third_key original_memo_miss rfl rfl original_enhanced_core original_memo_insert

theorem original_irrel_core_sound :
    firstEnv.IsDefEq 0 [] secondValue idProof idType ∧
      EqReach proofDb firstEnv 0 [] idType (enhancedCore firstEnv 0 [] idType) enhancedState := by
  have reach : EqReach proofDb firstEnv 0 [] idType (enhancedCore firstEnv 0 [] idType) coreState := .empty _
  have valid := eq_reachable_valid _ _ _ _ _ _ _ (enhanced_core_sound _ _ _ _) reach
  exact ⟨(defeq_step_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid rfl rfl actual_second_typed
      (enhanced_core_sound _ _ _ _) original_irrel_core_path).1,
    .step reach rfl rfl actual_second_typed original_irrel_core_path⟩

theorem original_reversed_memo_typed : firstEnv.IsDefEq 0 [] idProof secondValue idType := by
  have valid := eq_reachable_valid _ _ _ _ _ _ _ (enhanced_core_sound _ _ _ _) original_irrel_core_sound.2
  have hh : sourceGet m1.bits m1.table pairHash (pair 3 1)=some () := by
    rw [pair_symmetric 3 1]
    exact original_memo_hit
  exact typed_memo_hit proofDb firstEnv 0 [] idType idProof secondValue m1 3 1 valid.2 rfl rfl hh

#print axioms source_core_branch_accept
#print axioms original_memo_miss
#print axioms original_memo_insert
#print axioms original_memo_hit
#print axioms original_irrel_core_path
#print axioms original_irrel_core_sound
#print axioms original_reversed_memo_typed
end RustCore
