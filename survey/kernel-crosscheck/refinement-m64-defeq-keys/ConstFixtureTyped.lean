import ConstFixtureMiss
namespace RustInst
open KernelLevels RustConst RustCheck RustTypedReadback RustByteGate RustScope RustLevelFlags SleanMetadata Lean4Lean ChainFixture RestrictedDependent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem fixture_const_actual_typed :
    firstEnv.HasType 0 [] (.const `TinyChain.first []) idType :=
  (actual_const_branch_typed _ _ _ _ _ _ _ _ _ _ _ [] _ first_is_verified (by trivial)
    fixture_session_reach (.start) fixture_begin fixture_const_miss).1

#print axioms fixture_const_actual_typed
end RustInst
