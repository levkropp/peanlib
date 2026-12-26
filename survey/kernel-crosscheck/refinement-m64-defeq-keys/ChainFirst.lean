import ChainNames
namespace RustTypedReadback
open RustByteGate CanonicalJson Lean4Lean RestrictedDependent ChainFixture SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem chain_first_add : addTheoremRow chainRows VEnv.empty (.thm 2 4 6 [] [2])=some firstEnv := by
  change ((nameTable (chainRows.length+1) chainRows).bind fun names=>
    (TableLookup names 2).bind fun path=>
    (decodeName path).bind fun name=>
    (readTarget chainRows chainFirst).bind fun out=>
    if checkTheorem VEnv.empty 0 out.type out.value then VEnv.empty.addConst name ⟨0,out.type⟩ else none)=some firstEnv
  rw [chain_names_exact]
  change ((decodeName chainPathFirst).bind fun name => (readTarget chainRows chainFirst).bind fun out=>
    if checkTheorem VEnv.empty 0 out.type out.value then VEnv.empty.addConst name ⟨0,out.type⟩ else none)=some firstEnv
  rw [chain_first_name,chain_first_read]
  change (if checkTheorem VEnv.empty 0 idType idProof then VEnv.empty.addConst `TinyChain.first ⟨0,idType⟩ else none)=some firstEnv
  rw [chain_first_check]
  change VEnv.empty.addConst `TinyChain.first ⟨0,idType⟩=some firstEnv
  exact first_env_add


#print axioms chain_first_add
end RustTypedReadback
