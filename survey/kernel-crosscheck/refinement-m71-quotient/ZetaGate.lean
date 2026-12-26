import ZetaTyping
namespace RustZeta
open Lean4Lean RustApp RustCore RustEval RustIota RustTypedReadback RustByteGate RustLevelFlags SleanMetadata RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def readLetTarget (rows : List WRow) (t : Target) : Option TypedTarget := do
  let cap := rows.length+1
  let names ← nameTable cap rows
  if !paramsOkay names t.levelParams then none else
  let arena ← combinedReplay (completeHoles cap cap cap) (projectRows rows)
  let table ← readRaw names arena.tables.levels (List.replicate cap none) rows
  let ty ← TableLookup table t.typeId
  let val ← TableLookup table t.valueId
  let vty ← toLetVExpr t.levelParams ty
  let vval ← toLetVExpr t.levelParams val
  some ⟨t,ty,val,vty,vval⟩

theorem read_let_exact (rows : List WRow) (t : Target) (out : TypedTarget)
    (h : readLetTarget rows t=some out) :
    out.target=t ∧
    (∃ names arena table,
       nameTable (rows.length+1) rows=some names ∧
       combinedReplay (completeHoles (rows.length+1) (rows.length+1) (rows.length+1)) (projectRows rows)=some arena ∧
       readRaw names arena.tables.levels (List.replicate (rows.length+1) none) rows=some table ∧
       TableLookup table t.typeId=some out.rawType ∧ TableLookup table t.valueId=some out.rawValue) ∧
    toLetVExpr t.levelParams out.rawType=some out.type ∧ toLetVExpr t.levelParams out.rawValue=some out.value := by
  unfold readLetTarget at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨names,hn,hp,arena,ha,table,ht,ty,hy,val,hv,vt,hvt,vv,hvv,he⟩ := h
  subst out
  exact ⟨rfl,⟨names,arena,table,hn,ha,ht,hy,hv⟩,hvt,hvv⟩

def letTypedGate (env : VEnv) (expected : List Nat) (authorized : NamePath) (rows : List WRow) : Option TypedTarget := do
  let checked ← gate expected authorized rows
  let out ← readLetTarget rows checked.target
  if checkTheorem env out.target.levelParams.length out.type out.value then some out else none

theorem let_typed_gate_sound (env : VEnv) (expected : List Nat) (authorized : NamePath) (rows : List WRow)
    (out : TypedTarget) (h : letTypedGate env expected authorized rows=some out) :
    encodeRows rows=expected ∧
    CanonicalJson.Row.thm out.target.nameId out.target.typeId out.target.valueId out.target.levelParams out.target.all∈rows ∧
    toLetVExpr out.target.levelParams out.rawType=some out.type ∧ toLetVExpr out.target.levelParams out.rawValue=some out.value ∧
    env.HasType out.target.levelParams.length [] out.type (.sort .zero) ∧
    env.HasType out.target.levelParams.length [] out.value out.type := by
  unfold letTypedGate at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨checked,hc,hr,hcheck⟩ := h
  obtain ⟨he,_,_,hrow,_,_,_⟩ := gate_sound _ _ _ _ hc
  obtain ⟨ht,_,hy,hv⟩ := read_let_exact _ _ _ hr
  obtain ⟨ty,val⟩ := checkTheorem_sound hcheck
  exact ⟨he,by rw [ht];exact hrow,by rw [ht];exact hy,by rw [ht];exact hv,ty,val⟩

#print axioms read_let_exact
#print axioms let_typed_gate_sound
end RustZeta
