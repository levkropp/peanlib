import ChainReplay
namespace RustTypedReadback
open RustByteGate CanonicalJson Lean4Lean RestrictedDependent ChainFixture SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem chain_bundle : theoremBundleGate chainBytes chainRows=some secondEnv := by
  have hh : validHeader chainRows=true := by decide
  have hn : noAxioms chainRows=true := by decide
  unfold theoremBundleGate
  rw [if_pos ⟨actual_chain_bytes,hh,hn⟩]
  exact chain_replay

theorem chain_verified : Verified chainRows secondEnv := (theorem_bundle_sound _ _ _ chain_bundle).2.2.2

theorem chain_second_has_exact_type :
    secondEnv.constants `TinyChain.second=some ⟨0,idType⟩ ∧
    firstEnv.HasType 0 [] secondValue idType := by
  exact ⟨by rfl,(checkTheorem_sound chain_second_check).2⟩


#print axioms chain_bundle
#print axioms chain_verified
#print axioms chain_second_has_exact_type
end RustTypedReadback
