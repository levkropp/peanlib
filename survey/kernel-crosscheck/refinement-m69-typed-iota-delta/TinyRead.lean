import TinySource
namespace RustTypedReadback
open Lean4Lean RestrictedDependent RustByteGate FixtureGate
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem tiny_read_exact : readTarget rows tinyTarget=some tinyOut := by
  simp only [readTarget,exact_model_replay]
  rfl

theorem tiny_structural_check : checkTheorem VEnv.empty 0 idType idProof=true := by decide

theorem tiny_typed_fast : typedGate VEnv.empty rawBytes authorization rows=some tinyOut := by
  obtain ⟨out,h,he⟩ := tiny_source_target
  unfold typedGate
  rw [h]
  change ((readTarget rows out.target).bind fun r =>
    if checkTheorem VEnv.empty r.target.levelParams.length r.type r.value then some r else none)=some tinyOut
  rw [he,tiny_read_exact]
  change (if checkTheorem VEnv.empty 0 idType idProof then some tinyOut else none)=some tinyOut
  rw [tiny_structural_check]
  rfl

theorem tiny_typed_rejects_swapped : typedGate VEnv.empty rawBytes authorization tamperedRows=none := by
  unfold typedGate
  rw [swapped_type_value_rejected]
  rfl

theorem tiny_typed_rejects_wrong_target : typedGate VEnv.empty rawBytes [.str [88]] rows=none := by
  unfold typedGate
  rw [wrong_name_rejected]
  rfl

theorem tiny_exact_typing :
    VEnv.empty.HasType 0 [] tinyOut.type (.sort .zero) ∧
    VEnv.empty.HasType 0 [] tinyOut.value tinyOut.type :=
  (typed_gate_sound _ _ _ _ _ tiny_typed_fast).2.2.2.2

#print axioms tiny_read_exact
#print axioms tiny_structural_check
#print axioms tiny_typed_fast
#print axioms tiny_typed_rejects_swapped
#print axioms tiny_typed_rejects_wrong_target
#print axioms tiny_exact_typing
end RustTypedReadback
