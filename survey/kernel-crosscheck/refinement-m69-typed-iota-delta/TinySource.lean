import BoundTyped
import FixtureAccept
namespace RustTypedReadback
open Lean4Lean RestrictedDependent RustByteGate FixtureGate
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def tinyTarget : Target := ⟨2,4,6,[],[2]⟩
def tinyRawType : RawExpr :=
  .pi [.str [80]] (.sort .zero) (.pi [.str [104]] (.bvar 0) (.bvar 1) .default) .default
def tinyRawValue : RawExpr :=
  .lam [.str [80]] (.sort .zero) (.lam [.str [104]] (.bvar 0) (.bvar 0) .default) .default
def tinyOut : TypedTarget := ⟨tinyTarget,tinyRawType,tinyRawValue,idType,idProof⟩

theorem tiny_source_target : ∃ out, gate rawBytes authorization rows=some out ∧ out.target=tinyTarget := by
  obtain ⟨out,h,hn,ht,hv,_,_⟩ := fixture_semantic_result
  have hm := (gate_sound _ _ _ _ h).2.2.2.1
  have hp : out.target.levelParams=[] ∧ out.target.all=[2] := by
    simp [FixtureGate.rows,hn,ht,hv] at hm
    exact hm
  cases he : out.target with
  | mk n t v ls a =>
    simp [he] at hn ht hv hp
    subst n;subst t;subst v
    obtain ⟨hp,ha⟩ := hp
    subst ls;subst a
    exact ⟨out,h,by rw [he];rfl⟩

#print axioms tiny_source_target
end RustTypedReadback
