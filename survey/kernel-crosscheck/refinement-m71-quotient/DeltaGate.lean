import DeltaRun
import NameConcrete
namespace RustDelta
open RustByteGate CanonicalJson RustTypedReadback Lean4Lean RustApp RustCore RustEval RustIota RestrictedDependent SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def defCandidate (names : NameTable) (auth : NamePath) : WRow→Option (Target × Hints)
  | .defn n t v ps all h .safe =>
    if TableLookup names n=some auth ∧ all=[n] then some (⟨n,t,v,ps,all⟩,h) else none
  | _=>none

def selectDefinition (names : NameTable) (auth : NamePath) (rows : List WRow) : Option (Target × Hints) :=
  match rows.filterMap (defCandidate names auth) with
  | [x]=>some x
  | _=>none

theorem def_candidate_exact (names : NameTable) (auth : NamePath) (r : WRow) (t : Target) (hints : Hints)
    (h : defCandidate names auth r=some (t,hints)) :
    r=.defn t.nameId t.typeId t.valueId t.levelParams t.all hints .safe ∧
    t.all=[t.nameId] ∧ TableLookup names t.nameId=some auth := by
  cases r <;> simp [defCandidate] at h
  case defn n ty v ls all hint safety =>
    cases safety <;> simp at h
    case safe =>
      obtain ⟨⟨hn,ha⟩,he,hintEq⟩ := h
      subst t; subst hints
      exact ⟨rfl,ha,hn⟩

theorem selected_definition_exact (names : NameTable) (auth : NamePath) (rows : List WRow)
    (t : Target) (hint : Hints) (h : selectDefinition names auth rows=some (t,hint)) :
    Row.defn t.nameId t.typeId t.valueId t.levelParams t.all hint .safe∈rows ∧
    t.all=[t.nameId] ∧ TableLookup names t.nameId=some auth := by
  unfold selectDefinition at h
  split at h
  · rename_i x hx
    have he:=Option.some.inj h
    subst x
    have hm : (t,hint)∈rows.filterMap (defCandidate names auth) := by rw [hx];simp
    obtain ⟨r,hr,hc⟩ := List.mem_filterMap.mp hm
    obtain ⟨he,ha,hn⟩ := def_candidate_exact _ _ _ _ _ hc
    exact ⟨he ▸ hr,ha,hn⟩
  · cases h

def definitionGate (env : VEnv) (expected : List Nat) (auth : NamePath) (rows : List WRow) :
    Option (TypedTarget × VEnv) :=
  if encodeRows rows=expected ∧ noAxioms rows=true ∧ validHeader rows=true then
    (nameTable (rows.length+1) rows).bind fun names =>
    (selectDefinition names auth rows).bind fun x =>
    (decodeName auth).bind fun n =>
    (readTarget rows x.1).bind fun out =>
    (sourceCheckedDefinition env n ⟨x.1.levelParams.length,out.type⟩ out.value).bind fun next =>
    some (out,next)
  else none

theorem definition_gate_sound (env next : VEnv) (expected : List Nat) (auth : NamePath)
    (rows : List WRow) (out : TypedTarget) (ho : env.Ordered)
    (h : definitionGate env expected auth rows=some (out,next)) :
    encodeRows rows=expected ∧ noAxioms rows=true ∧
    (∃ hint, Row.defn out.target.nameId out.target.typeId out.target.valueId out.target.levelParams out.target.all hint .safe∈rows) ∧
    toVExpr out.target.levelParams out.rawType=some out.type ∧
    toVExpr out.target.levelParams out.rawValue=some out.value ∧
    next.Ordered ∧ (∃ n, decodeName auth=some n ∧
      next.defeqs (definitionEq n ⟨out.target.levelParams.length,out.type⟩ out.value)) := by
  unfold definitionGate at h
  split at h
  · rename_i hheader
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨names,hn,x,hx,n,hnd,v,hv,mid,hm,he⟩ := h
    obtain ⟨target,hint⟩ := x
    cases he
    have ⟨hr,_,_⟩ := selected_definition_exact _ _ _ _ _ hx
    have ⟨het,_,_,hy,hval⟩ := read_target_exact _ _ _ hv
    have ⟨htyped,heq,_⟩ := source_definition_sound _ _ _ _ _ ho hm
    exact ⟨hheader.1,hheader.2.1,⟨hint,het ▸ hr⟩,het ▸ hy,het ▸ hval,htyped,
      ⟨n,hnd,het ▸ heq⟩⟩
  · cases h

def deltaPath : NamePath := [.str [84,105,110,121,68,101,108,116,97],.str [105,100]]

theorem actual_delta_gate :
    definitionGate VEnv.empty deltaBytes deltaPath deltaRows=some (typedOut,deltaEnv) := by
  unfold definitionGate
  rw [exact_delta_bytes]
  have h : noAxioms deltaRows=true ∧ validHeader deltaRows=true := by decide
  simp only [h.1,h.2,and_self,↓reduceIte]
  have hp (pre : Lean.Name) :
      decodePart pre (.str [84,105,110,121,68,101,108,116,97])=some (.str pre "TinyDelta") := by
    have hb : (⟨([84,105,110,121,68,101,108,116,97].map UInt8.ofNat).toArray⟩:ByteArray)="TinyDelta".toUTF8 := rfl
    apply decode_part_of_string pre _ "TinyDelta" hb
    rw [←hb]
    cbv
  have hi (pre : Lean.Name) :
      decodePart pre (.str [105,100])=some (.str pre "id") := by
    have hb : (⟨([105,100].map UInt8.ofNat).toArray⟩:ByteArray)="id".toUTF8 := rfl
    apply decode_part_of_string pre _ "id" hb
    rw [←hb]
    cbv
  have hn : decodeName deltaPath=some `TinyDelta.id := by
    simp [decodeName,decodeNameAux,deltaPath,hp,hi]
  simp only [Option.bind_eq_some_iff]
  refine ⟨_,rfl,(deltaTarget,.regular 1),rfl,_,hn,typedOut,delta_read_exact,deltaEnv,?_,rfl⟩
  exact actual_definition_accept

#print axioms def_candidate_exact
#print axioms selected_definition_exact
#print axioms definition_gate_sound
#print axioms actual_delta_gate
end RustDelta
