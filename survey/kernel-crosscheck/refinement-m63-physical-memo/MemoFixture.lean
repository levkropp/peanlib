import MemoReach
import ClosureFixture
namespace RustEval
open Lean4Lean RustApp RustTypedReadback RustByteGate ChainFixture SleanMetadata
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def fixtureBodyRaw : RawExpr :=
  .app (.app (.constant chainPathFirst []) (.bvar 1)) (.bvar 0)
def fixtureDb : EvalDb :=
  ⟨fun i=>if i=0 then some (secondRawValue,[]) else if i=1 then some (fixtureBodyRaw,[])
    else if i=2 then some (.bvar 0,[]) else none,
    fun i=>if i=1 then some pushed else none,
    fun i=>if i=0 then some [] else none⟩

def closedKey : EvalKey := ⟨0,1,0⟩
def canonicalKey : EvalKey := ⟨0,0,0⟩
def openKey : EvalKey := ⟨1,1,0⟩
def variableKey : EvalKey := ⟨2,1,0⟩
def stateClosed : EvalCache := evalDirectWrite (persistentWrite EvalCache.empty canonicalKey secondValue)
    canonicalKey secondValue
def stateOpen : EvalCache := evalDirectWrite stateClosed openKey actualClosureBody

theorem fixture_closed_select : selectKey fixtureDb closedKey=some (canonicalKey,false) := by
  simp [selectKey,fixtureDb,closedKey,canonicalKey,envFor,secondRawValue,toVExpr,chain_first_name,
    RustCheck.translate,chooseKey,isBVar,eraseMetadata,build,nativeRange]
  rfl

theorem fixture_closed_value : evalExpected fixtureDb canonicalKey=some secondValue := by
  simp [evalExpected,fixtureDb,canonicalKey,envFor,secondRawValue,toVExpr,chain_first_name,
    RustCheck.translate,secondValue,evalReadback,under,liftEnv,lookup,VExpr.instL]
  exact ⟨rfl,rfl⟩

theorem fixture_closed_miss : evalStep fixtureDb EvalCache.empty closedKey=some (secondValue,stateClosed) := by
  simp only [evalStep,source_eval_node,source_eval_slow,Bool.and_self,↓reduceIte]
  rw [fixture_closed_select]
  change evalSlow fixtureDb EvalCache.empty canonicalKey=some (secondValue,stateClosed)
  simp only [evalSlow,canonicalKey,EvalCache.empty,↓reduceIte]
  rw [show evalExpected fixtureDb ⟨0,0,0⟩=some secondValue from fixture_closed_value]
  rfl

theorem fixture_closed_hit : evalStep fixtureDb stateClosed closedKey=some (secondValue,stateClosed) := by
  simp only [evalStep,source_eval_node,source_eval_slow,Bool.and_self,↓reduceIte]
  rw [fixture_closed_select]
  rfl

theorem fixture_open_select : selectKey fixtureDb openKey=some (openKey,false) := by
  simp [selectKey,fixtureDb,openKey,envFor,fixtureBodyRaw,toVExpr,chain_first_name,RustCheck.translate,
    chooseKey,isBVar,eraseMetadata,build,nativeRange]
  decide

theorem fixture_open_value : evalExpected fixtureDb openKey=some actualClosureBody := by
  simp [evalExpected,fixtureDb,openKey,envFor,fixtureBodyRaw,toVExpr,chain_first_name,
    RustCheck.translate,actualClosureBody,actualHead,actualArgs,apps,evalReadback,pushed,lookup,VExpr.instL]

theorem fixture_open_miss : evalStep fixtureDb stateClosed openKey=some (actualClosureBody,stateOpen) := by
  simp only [evalStep,source_eval_node,source_eval_slow,Bool.and_self,↓reduceIte]
  rw [fixture_open_select]
  change evalSlow fixtureDb stateClosed openKey=some (actualClosureBody,stateOpen)
  simp only [evalSlow,openKey,show (1:Nat)≠0 by decide,↓reduceIte]
  rw [show evalExpected fixtureDb ⟨1,1,0⟩=some actualClosureBody from fixture_open_value]
  rfl

theorem fixture_open_hit : evalStep fixtureDb stateOpen openKey=some (actualClosureBody,stateOpen) := by
  simp only [evalStep,source_eval_node,source_eval_slow,Bool.and_self,↓reduceIte]
  rw [fixture_open_select]
  rfl

theorem fixture_reachable : EvalReach fixtureDb stateOpen :=
  .step (.step (.empty _) fixture_closed_miss) fixture_open_miss

theorem fixture_bad_expr : evalStep fixtureDb stateOpen ⟨9,1,0⟩=none := by
  simp [evalStep,source_eval_node,source_eval_slow,selectKey,fixtureDb]
theorem fixture_bad_env : evalStep fixtureDb stateOpen ⟨1,9,0⟩=none := by
  simp [evalStep,source_eval_node,source_eval_slow,selectKey,fixtureDb,envFor]

#print axioms fixture_closed_select
#print axioms fixture_closed_value
#print axioms fixture_closed_miss
#print axioms fixture_closed_hit
#print axioms fixture_open_select
#print axioms fixture_open_value
#print axioms fixture_open_miss
#print axioms fixture_open_hit
#print axioms fixture_reachable
#print axioms fixture_bad_expr
#print axioms fixture_bad_env
end RustEval
