import ChainNames
namespace RustTypedReadback
open RustByteGate CanonicalJson Lean4Lean RestrictedDependent ChainFixture SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem chain_out_of_order_rejected : addTheoremRow chainRows VEnv.empty (.thm 5 4 11 [] [5])=none := by
  change ((nameTable (chainRows.length+1) chainRows).bind fun names=>
    (TableLookup names 5).bind fun path=>
    (decodeName path).bind fun name=>
    (readTarget chainRows chainSecond).bind fun out=>
    if checkTheorem VEnv.empty 0 out.type out.value then VEnv.empty.addConst name ⟨0,out.type⟩ else none)=none
  rw [chain_names_exact]
  change ((decodeName chainPathSecond).bind fun name => (readTarget chainRows chainSecond).bind fun out=>
    if checkTheorem VEnv.empty 0 out.type out.value then VEnv.empty.addConst name ⟨0,out.type⟩ else none)=none
  rw [chain_second_name,chain_second_read]
  change (if checkTheorem VEnv.empty 0 idType secondValue then VEnv.empty.addConst `TinyChain.second ⟨0,idType⟩ else none)=none
  rw [chain_second_unknown_rejected]
  rfl


#print axioms chain_out_of_order_rejected
end RustTypedReadback
