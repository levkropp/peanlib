import FixtureBytes
import ModelReplay
namespace FixtureGate
open RustByteGate CanonicalJson
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem fixture_accepted : (gate rawBytes authorization rows).isSome=true := by rw [exact_model_gate]; cbv
theorem wrong_name_rejected : gate rawBytes [.str [88]] rows=none := by rw [exact_model_gate]; cbv
def tamperedRows : List WRow := rows.dropLast++[.thm 2 6 4 [] [2]]
theorem swapped_type_value_rejected : gate rawBytes authorization tamperedRows=none := by rw [exact_model_gate]; cbv
#print axioms fixture_accepted
#print axioms wrong_name_rejected
#print axioms swapped_type_value_rejected
theorem fixture_ids_exact : (gate rawBytes authorization rows).map
    (fun r => (r.target.nameId,r.target.typeId,r.target.valueId))=some (2,4,6) := by
  rw [exact_model_gate]
  cbv

theorem fixture_semantic_result :
    ∃ out, gate rawBytes authorization rows=some out ∧ out.target.nameId=2 ∧
      out.target.typeId=4 ∧ out.target.valueId=6 ∧ ClosedRich out.typeRow ∧ ClosedRich out.valueRow := by
  cases h : gate rawBytes authorization rows with
  | none =>
    have hh := fixture_accepted
    rw [h] at hh
    cases hh
  | some out =>
    have ids := fixture_ids_exact
    rw [h] at ids
    simp at ids
    have hs := gate_sound rawBytes authorization rows out h
    exact ⟨out,rfl,ids.1,ids.2.1,ids.2.2,hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩

#print axioms fixture_ids_exact
#print axioms fixture_semantic_result
end FixtureGate
