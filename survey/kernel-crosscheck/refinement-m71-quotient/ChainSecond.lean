import ChainNames
namespace RustTypedReadback
open RustByteGate CanonicalJson Lean4Lean RestrictedDependent ChainFixture SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem chain_second_add : addTheoremRow chainRows firstEnv (.thm 5 4 11 [] [5])=some secondEnv := by
  change ((nameTable (chainRows.length+1) chainRows).bind fun names=>
    (TableLookup names 5).bind fun path=>
    (decodeName path).bind fun name=>
    (readTarget chainRows chainSecond).bind fun out=>
    if checkTheorem firstEnv 0 out.type out.value then firstEnv.addConst name ⟨0,out.type⟩ else none)=some secondEnv
  rw [chain_names_exact]
  change ((decodeName chainPathSecond).bind fun name => (readTarget chainRows chainSecond).bind fun out=>
    if checkTheorem firstEnv 0 out.type out.value then firstEnv.addConst name ⟨0,out.type⟩ else none)=some secondEnv
  rw [chain_second_name,chain_second_read]
  change (if checkTheorem firstEnv 0 idType secondValue then firstEnv.addConst `TinyChain.second ⟨0,idType⟩ else none)=some secondEnv
  rw [chain_second_check]
  change firstEnv.addConst `TinyChain.second ⟨0,idType⟩=some secondEnv
  exact second_env_add


#print axioms chain_second_add
end RustTypedReadback
