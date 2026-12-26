import ChainRead
namespace RustTypedReadback
open RustByteGate CanonicalJson Lean4Lean RestrictedDependent ChainFixture SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def chainNames : NameTable := [some [],some [.str [84,105,110,121,67,104,97,105,110]],some chainPathFirst,
  some [.str [80]],some [.str [104]],some chainPathSecond]++List.replicate 15 none

theorem chain_names_exact : nameTable (chainRows.length+1) chainRows=some chainNames := by rfl

theorem first_env_add : VEnv.empty.addConst `TinyChain.first ⟨0,idType⟩=some firstEnv := by
  simp [VEnv.addConst,VEnv.empty,firstEnv,eq_comm]

theorem second_env_add : firstEnv.addConst `TinyChain.second ⟨0,idType⟩=some secondEnv := by
  simp [VEnv.addConst,firstEnv,secondEnv,eq_comm]


#print axioms chain_names_exact
#print axioms first_env_add
#print axioms second_env_add
end RustTypedReadback
