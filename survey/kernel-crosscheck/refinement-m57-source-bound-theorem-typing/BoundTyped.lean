import RawReadback
import Dependent
namespace RustTypedReadback
open RustByteGate RustLevelFlags SleanMetadata KernelLevels RustCheck Lean4Lean RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

structure TypedTarget where
  target : Target
  rawType : RawExpr
  rawValue : RawExpr
  type : VExpr
  value : VExpr

def paramsOkay (names : NameTable) (ps : List Nat) : Bool :=
  decide ps.Nodup && ps.all (fun id => (TableLookup names id).isSome)

def readTarget (rows : List WRow) (t : Target) : Option TypedTarget := do
  let cap := rows.length+1
  let names ← nameTable cap rows
  if !paramsOkay names t.levelParams then none else
  let arena ← combinedReplay (completeHoles cap cap cap) (projectRows rows)
  let table ← readRaw names arena.tables.levels (List.replicate cap none) rows
  let ty ← TableLookup table t.typeId
  let val ← TableLookup table t.valueId
  let vty ← toVExpr t.levelParams ty
  let vval ← toVExpr t.levelParams val
  some ⟨t,ty,val,vty,vval⟩

theorem read_target_exact (rows : List WRow) (t : Target) (out : TypedTarget)
    (h : readTarget rows t=some out) :
    out.target=t ∧ paramsOkay (by exact (nameTable (rows.length+1) rows).getD []) t.levelParams=true ∧
    (∃ names arena table,
      nameTable (rows.length+1) rows=some names ∧
      combinedReplay (completeHoles (rows.length+1) (rows.length+1) (rows.length+1)) (projectRows rows)=some arena ∧
      readRaw names arena.tables.levels (List.replicate (rows.length+1) none) rows=some table ∧
      TableLookup table t.typeId=some out.rawType ∧ TableLookup table t.valueId=some out.rawValue) ∧
    toVExpr t.levelParams out.rawType=some out.type ∧ toVExpr t.levelParams out.rawValue=some out.value := by
  unfold readTarget at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨names,hn,hp,arena,ha,table,ht,ty,hy,val,hv,vt,hvt,vv,hvv,he⟩ := h
  subst out
  refine ⟨rfl,?_,⟨names,arena,table,hn,ha,ht,hy,hv⟩,hvt,hvv⟩
  rw [hn]
  exact hp

def typedGate (env : VEnv) (expected : List Nat) (authorized : NamePath) (rows : List WRow) : Option TypedTarget := do
  let checked ← gate expected authorized rows
  let out ← readTarget rows checked.target
  if checkTheorem env out.target.levelParams.length out.type out.value then some out else none

/-- Independent full source theorem typing in the six-constructor fragment.
Source authorization and exact proof/value readback are not interchangeable.
This is not yet a native slean execution correspondence theorem. -/
theorem typed_gate_sound (env : VEnv) (expected : List Nat) (authorized : NamePath) (rows : List WRow)
    (out : TypedTarget) (h : typedGate env expected authorized rows=some out) :
    encodeRows rows=expected ∧
    CanonicalJson.Row.thm out.target.nameId out.target.typeId out.target.valueId out.target.levelParams out.target.all∈rows ∧
    toVExpr out.target.levelParams out.rawType=some out.type ∧
    toVExpr out.target.levelParams out.rawValue=some out.value ∧
    env.HasType out.target.levelParams.length [] out.type (.sort .zero) ∧
    env.HasType out.target.levelParams.length [] out.value out.type := by
  unfold typedGate at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨checked,hc,hr,hcheck⟩ := h
  obtain ⟨he,_,_,hrow,_,_,_⟩ := gate_sound _ _ _ _ hc
  obtain ⟨ht,_,_,hy,hv⟩ := read_target_exact _ _ _ hr
  obtain ⟨ty,val⟩ := checkTheorem_sound hcheck
  exact ⟨he,by rw [ht];exact hrow,by rw [ht];exact hy,by rw [ht];exact hv,ty,val⟩

theorem typed_gate_bad_bytes (env : VEnv) (expected : List Nat) (authorized : NamePath) (rows : List WRow)
    (h : encodeRows rows≠expected) : typedGate env expected authorized rows=none := by
  simp [typedGate,gate_bad_bytes_rejected _ _ _ h]

#print axioms read_target_exact
#print axioms typed_gate_sound
#print axioms typed_gate_bad_bytes
end RustTypedReadback
