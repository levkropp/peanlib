import ConstFixtureTyped
namespace RustInst
open KernelLevels RustConst RustCheck RustTypedReadback RustByteGate RustScope RustLevelFlags SleanMetadata Lean4Lean ChainFixture RestrictedDependent
set_option maxHeartbeats 8000000

theorem fixture_const_hit : runConst chainRows firstEnv fixtureSession fixtureRawCache .safeMode [] 0 2 0 [] []=some fixtureOut := by
  have hc : constTypeRaw chainRows fixtureSession.db fixtureRawCache 2 0=some (fixtureRawCache,tinyRawType) := by
    simp [constTypeRaw,fixtureRawCache,writeConstMemo]
  exact run_const_complete chainRows firstEnv fixtureSession fixtureRawCache .safeMode [] 0 2 0 [] []
    chainNames chainPathFirst `TinyChain.first ⟨0,idType⟩ emptyMemo ⟨[],0⟩ [] fixtureRawCache tinyRawType idType
    chain_names_exact rfl chain_first_name rfl fixture_use rfl rfl hc rfl

theorem run_const_unknown (rows : List WRow) (env : VEnv) (s : Session) (cm : ConstMemo)
    (mode : Safety) (block : List Nat) (psId c ls : Nat) (cur ids : List Nat)
    (names : NameTable) (path : NamePath) (name : Lean.Name)
    (hn : nameTable (rows.length+1) rows=some names) (hp : TableLookup names c=some path)
    (hd : decodeName path=some name) (hc : env.constants name=none) :
    runConst rows env s cm mode block psId c ls cur ids=none := by
  simp [runConst,source_check_node,source_const_type,hn,hp,hd,hc]

theorem fixture_unknown_const_rejected : runConst chainRows VEnv.empty fixtureSession emptyConstMemo .safeMode [] 0 2 0 [] []=none :=
  run_const_unknown _ _ _ _ _ _ _ _ _ _ _ chainNames chainPathFirst `TinyChain.first chain_names_exact rfl chain_first_name rfl

#print axioms fixture_const_hit
#print axioms run_const_unknown
#print axioms fixture_unknown_const_rejected
end RustInst
