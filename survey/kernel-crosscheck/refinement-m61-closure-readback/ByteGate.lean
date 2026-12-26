import Combined
import Rows
namespace RustByteGate
open CanonicalJson RustLevelFlags SleanMetadata
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unnecessarySimpa false
abbrev WRow := CanonicalJson.Row

/-- The candidate typed rows are untrusted. We compare the whole canonical
re-encoded stream, including all payloads, declaration rows, original IDs,
names and line breaks, to independently authorized actual source bytes. -/
def encodeRows (rows : List WRow) : List Nat := frame (rows.map (fun r => r.json.bytes))

theorem row_stream_identity (a b : List WRow) (h : encodeRows a=encodeRows b) : a=b := by
  have hh : a.map CanonicalJson.Row.json=b.map CanonicalJson.Row.json := jsonStreamIdentity
    (by simpa [encodeRows,List.map_map,Function.comp_def] using h)
  clear h
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hh
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at hh
      rw [CanonicalJson.Row.json_injective hh.1,ih ys hh.2]

inductive NamePart where
  | str (bytes : List Nat)
  | num (n : Nat)
deriving DecidableEq, Repr
abbrev NamePath := List NamePart
abbrev NameTable := SparseTable NamePath

def publishName (table : NameTable) (id pre : Nat) (part : NamePart) : Option NameTable := do
  if pre<id then
    let p ← TableLookup table pre
    let path := p++[part]
    if some path∈table then none else fill table id path
  else none

def nameStep (table : NameTable) : WRow→Option NameTable
  | .nameStr id pre bytes => publishName table id pre (.str bytes)
  | .nameNum id pre n => publishName table id pre (.num n)
  | _ => some table

def readNames (table : NameTable) : List WRow→Option NameTable
  | [] => some table
  | r::rs => do readNames (← nameStep table r) rs

def nameTable (n : Nat) (rows : List WRow) : Option NameTable := do
  readNames (← fill (List.replicate n none) 0 []) rows

structure Target where
  nameId : Nat
  typeId : Nat
  valueId : Nat
  levelParams : List Nat
  all : List Nat
deriving DecidableEq, Repr

/-- Target authority is an independently authorized structured name path, not
an untrusted candidate numeric theorem/type/proof ID. Only actual selected
theorem rows in the byte-bound stream supply these IDs. -/
def targetCandidate (names : NameTable) (authorized : NamePath) : WRow→Option Target
  | .thm n t v ls all =>
    if TableLookup names n=some authorized then some ⟨n,t,v,ls,all⟩ else none
  | _ => none

def selectTarget (names : NameTable) (authorized : NamePath) (rows : List WRow) : Option Target :=
  match rows.filterMap (targetCandidate names authorized) with
  | [t] => some t
  | _ => none

theorem target_candidate_exact (names : NameTable) (authorized : NamePath) (r : WRow)
    (t : Target) (h : targetCandidate names authorized r=some t) :
    r=.thm t.nameId t.typeId t.valueId t.levelParams t.all ∧
      TableLookup names t.nameId=some authorized := by
  cases r <;> simp [targetCandidate] at h
  case thm n ty v ls all =>
    obtain ⟨hn,he⟩ := h
    subst t
    exact ⟨rfl,hn⟩

theorem selected_target_exact (names : NameTable) (authorized : NamePath) (rows : List WRow) (t : Target)
    (h : selectTarget names authorized rows=some t) :
    CanonicalJson.Row.thm t.nameId t.typeId t.valueId t.levelParams t.all∈rows ∧
      TableLookup names t.nameId=some authorized := by
  unfold selectTarget at h
  split at h
  · rename_i t' he
    have ht := Option.some.inj h
    subst t'
    have hm : t∈rows.filterMap (targetCandidate names authorized) := by rw [he]; simp
    obtain ⟨r,hr,hc⟩ := List.mem_filterMap.mp hm
    obtain ⟨hrow,hn⟩ := target_candidate_exact names authorized r t hc
    rw [hrow] at hr
    exact ⟨hr,hn⟩
  · cases h

/-- Exact row projection to source-style metadata publication events. A const
row's actual universe list is inline in NDJSON; a fresh logical LevelsId is
deterministically its expression ID, in the separate list table. There are
no free/metavariable expression rows or universe mvar rows in this formal
canonical export schema. The declaration/name/payload fields are still bound
by the exact byte stream, though irrelevant to local closure. -/
def rowSteps : WRow→List CombinedStep
  | .levelSucc id a => [.levelOrList (.level id (.succ a))]
  | .levelMax id a b => [.levelOrList (.level id (.max a b))]
  | .levelIMax id a b => [.levelOrList (.level id (.imax a b))]
  | .levelParam id n => [.levelOrList (.level id (.param n))]
  | .bvar id i => [.expr id false (.bvar i)]
  | .sort id a => [.expr id false (.sort a)]
  | .constant id _ us => [.levelOrList (.list id us),.expr id false (.const id)]
  | .app id f a => [.expr id false (.app f a)]
  | .lam id _ t b _ => [.expr id false (.lam t b)]
  | .pi id _ t b _ => [.expr id false (.pi t b)]
  | .letE id _ t v b nd => [.expr id nd (.letE t v b)]
  | .proj id _ _ e => [.expr id false (.proj e)]
  | .natVal id n => [.expr id (decide (2^64≤n)) .natLit]
  | .strVal id _ => [.expr id false .strLit]
  | .mdataEmpty id e => [.expr id false (.mdata e)]
  | _ => []

def projectRows (rows : List WRow) : List CombinedStep :=
  .levelOrList (.level 0 .zero)::rows.flatMap rowSteps

def isAxiomRow : WRow→Bool
  | .axiomR .. => true
  | _ => false

def noAxioms (rows : List WRow) : Bool := rows.all (fun r => !isAxiomRow r)

def versionBytes : List Nat := [52,46,51,51,46,49]
def stockHashBytes : List Nat := "819816b2e0a3bf405af45ae5c7af2491d8f5bee6".toList.map Char.toNat

def validHeader : List WRow→Bool
  | .metadata v hash::rest =>
    v==versionBytes && hash==stockHashBytes &&
      rest.all (fun r => match r with | .metadata .. => false | _ => true)
  | _ => false

structure Result where
  target : Target
  typeRow : BoundRow
  valueRow : BoundRow

/-- Exact source bytes, structured target name and entire typed row certificate.
The byte encoder is purely checked; no untrusted JSON parser is trusted with
acceptance. This is only a local closedness/target-binding gate, not proof
typing or full logical axiom closure. Caps are derived from row count to
bound table indices, not trusted caller metadata. -/
def gate (expected : List Nat) (authorized : NamePath) (rows : List WRow) : Option Result := do
  if encodeRows rows=expected ∧ validHeader rows=true ∧ noAxioms rows=true then
    let cap := rows.length+1
    let names ← nameTable cap rows
    let t ← selectTarget names authorized rows
    let arena ← combinedReplay (completeHoles cap cap cap) (projectRows rows)
    let ty ← TableLookup arena.exprs t.typeId
    let val ← TableLookup arena.exprs t.valueId
    let ht ← RustClosed.executeClosed ExactClosed.checkRust true (some ty.packed)
    let hv ← RustClosed.executeClosed ExactClosed.checkRust true (some val.packed)
    if ht && hv then some ⟨t,ty,val⟩ else none
  else none

def ClosedRich (r : BoundRow) : Prop :=
  ScopedAt (project r.tree) 0 ∧ contains (project r.tree) .fvar=false ∧
  contains (project r.tree) .exprMVar=false ∧ genuineLevelMeta r.tree=false

theorem gate_sound (expected : List Nat) (authorized : NamePath) (rows : List WRow) (out : Result)
    (h : gate expected authorized rows=some out) :
    encodeRows rows=expected ∧ validHeader rows=true ∧ noAxioms rows=true ∧
    CanonicalJson.Row.thm out.target.nameId out.target.typeId out.target.valueId out.target.levelParams out.target.all∈rows ∧
    (∃ names, nameTable (rows.length+1) rows=some names ∧
      TableLookup names out.target.nameId=some authorized) ∧ ClosedRich out.typeRow ∧ ClosedRich out.valueRow := by
  unfold gate at h
  split at h
  · rename_i checks
    rcases checks with ⟨hb,hh,ha⟩
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨names,hn,t,ht,arena,har,ty,hy,val,hv,hbt,hbv,he⟩ := h
    subst out
    obtain ⟨htarget,hname⟩ := selected_target_exact names authorized rows t ht
    exact ⟨hb,hh,ha,htarget,⟨names,hn,hname⟩,
      actual_full_closed_genuine _ _ _ arena _ har t.typeId ty hy hbt,
      actual_full_closed_genuine _ _ _ arena _ har t.valueId val hv hbv⟩
  · cases h

theorem gate_exact_unique_rows (expected : List Nat) (authorized : NamePath) (a b : List WRow)
    (x y : Result) (ha : gate expected authorized a=some x) (hb : gate expected authorized b=some y) :
    a=b := by
  exact row_stream_identity a b ((gate_sound _ _ _ _ ha).1.trans (gate_sound _ _ _ _ hb).1.symm)

#print axioms row_stream_identity
#print axioms selected_target_exact
#print axioms gate_sound
#print axioms gate_exact_unique_rows


theorem gate_readback_exact (expected : List Nat) (authorized : NamePath) (rows : List WRow) (out : Result)
    (h : gate expected authorized rows=some out) :
    ∃ arena, combinedReplay (completeHoles (rows.length+1) (rows.length+1) (rows.length+1))
        (projectRows rows)=some arena ∧
      TableLookup arena.exprs out.target.typeId=some out.typeRow ∧
      TableLookup arena.exprs out.target.valueId=some out.valueRow := by
  unfold gate at h
  split at h
  · simp [Option.bind_eq_some_iff] at h
    obtain ⟨names,hn,t,ht,arena,har,ty,hy,val,hv,hbt,hbv,he⟩ := h
    subst out
    exact ⟨arena,har,hy,hv⟩
  · cases h

theorem gate_bad_bytes_rejected (expected : List Nat) (authorized : NamePath) (rows : List WRow)
    (h : encodeRows rows≠expected) : gate expected authorized rows=none := by
  simp [gate,h]

theorem same_target_id_same_name (expected : List Nat) (authA authB : NamePath) (rowsA rowsB : List WRow)
    (outA outB : Result) (ha : gate expected authA rowsA=some outA)
    (hb : gate expected authB rowsB=some outB) (hi : outA.target.nameId=outB.target.nameId) :
    authA=authB := by
  have he := row_stream_identity rowsA rowsB
    ((gate_sound expected authA rowsA outA ha).1.trans (gate_sound expected authB rowsB outB hb).1.symm)
  subst rowsB
  obtain ⟨_,_,_,_,⟨na,hna,hpa⟩,_,_⟩ := gate_sound expected authA rowsA outA ha
  obtain ⟨_,_,_,_,⟨nb,hnb,hpb⟩,_,_⟩ := gate_sound expected authB rowsA outB hb
  have hn : na=nb := Option.some.inj (hna.symm.trans hnb)
  subst nb
  rw [hi] at hpa
  exact Option.some.inj (hpa.symm.trans hpb)

#print axioms gate_readback_exact
#print axioms gate_bad_bytes_rejected
#print axioms same_target_id_same_name
end RustByteGate
