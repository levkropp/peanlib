import ConstFixtureBase
import ConstComplete
namespace RustInst
open KernelLevels RustConst RustCheck RustTypedReadback RustByteGate RustScope RustLevelFlags SleanMetadata Lean4Lean ChainFixture RestrictedDependent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem fixture_compute : computeConstRaw chainRows fixtureSession.db 2 0=some tinyRawType := by
  have hs : makeSub [] []=some ⟨[],[]⟩ := by simp [makeSub,source_mk_sub]
  exact (compute_const_raw_complete chainRows fixtureSession.db 2 0 chainFirst chainFirstOut
    ⟨[],0⟩ ⟨[],[]⟩ first_target_at chain_first_read rfl hs).trans (by rfl)

def fixtureRawCache := writeConstMemo emptyConstMemo (2,0) tinyRawType
def fixtureOut : ConstResult := ⟨emptyMemo,fixtureRawCache,.const `TinyChain.first [],idType⟩

#print axioms fixture_compute
end RustInst
