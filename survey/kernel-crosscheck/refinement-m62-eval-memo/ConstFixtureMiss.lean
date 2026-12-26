import ConstFixtureCompute
namespace RustInst
open KernelLevels RustConst RustCheck RustTypedReadback RustByteGate RustScope RustLevelFlags SleanMetadata Lean4Lean ChainFixture RestrictedDependent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem fixture_const_miss : runConst chainRows firstEnv fixtureSession emptyConstMemo .safeMode [] 0 2 0 [] []=some fixtureOut := by
  have hc : constTypeRaw chainRows fixtureSession.db emptyConstMemo 2 0=some (fixtureRawCache,tinyRawType) := by
    simp [constTypeRaw,emptyConstMemo,fixture_compute,fixtureRawCache]
  exact run_const_complete chainRows firstEnv fixtureSession emptyConstMemo .safeMode [] 0 2 0 [] []
    chainNames chainPathFirst `TinyChain.first ⟨0,idType⟩ emptyMemo ⟨[],0⟩ [] fixtureRawCache tinyRawType idType
    chain_names_exact rfl chain_first_name rfl fixture_use rfl rfl hc rfl
#print axioms fixture_const_miss
end RustInst
