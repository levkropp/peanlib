import NativeConst
import ChainFinal
namespace RustInst
open KernelLevels RustConst RustCheck RustTypedReadback RustByteGate RustScope RustLevelFlags SleanMetadata Lean4Lean ChainFixture RestrictedDependent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Actual TinyChain.second's source Const row (id 7, name id 2, empty
universe vector) read against the already verified first theorem only. -/
theorem first_is_verified : Verified chainRows firstEnv := by
  apply step_verified chainRows VEnv.empty firstEnv (.thm 2 4 6 [] [2]) _ .empty chain_first_add
  simp [chainRows]

def fixtureSession : Session := ⟨⟨[none],[some ⟨[],0⟩]⟩,emptyMemo⟩

theorem fixture_session_reach : RustScope.Reach fixtureSession := by
  apply RustScope.Reach.next (s:=fresh 1 1) (.start 1 1) (.publish (.list 0 []))
  simp [operate,RustScope.publish,fresh,publishList,assembleList,resolveList,list_flags_source,fill,fixtureSession]

theorem fixture_begin : beginDecl fixtureSession.db.lists 0 []=some 0 := by
  simp [beginDecl,source_begin,fixtureSession,TableLookup]

theorem first_target_at : originalTheoremAt chainRows 2=some chainFirst := by rfl
theorem first_decl_at : declaredAt chainRows 2=some ⟨.thm,[],4⟩ := by
  simp [declaredAt,first_target_at,chainFirst]

theorem fixture_use : use (declaredAt chainRows) fixtureSession.db fixtureSession.memo .safeMode [] 0 2 0 [] false=some emptyMemo := by
  simp only [use,source_use,source_restricted,source_unsafe]
  change ((declaredAt chainRows 2).bind fun d => (args fixtureSession.db 0 []).bind fun values =>
      if d.params.length≠values.trees.length then none else
      if acceptSafety .safeMode [] d.kind then perform fixtureSession.db fixtureSession.memo [] else none)=some emptyMemo
  rw [first_decl_at]
  rfl

#print axioms first_is_verified
#print axioms fixture_session_reach
#print axioms fixture_begin
#print axioms first_target_at
#print axioms first_decl_at
#print axioms fixture_use
end RustInst
