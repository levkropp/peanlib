import ByteGate
namespace RustByteGate
open RustLevelFlags CanonicalJson SleanMetadata
set_option maxHeartbeats 8000000

/-- Proof evaluation aid only: apply already stock-proved exact source
semantics once, rather than parsing the same fixed Rust functions on every
fixture row. Not a production checker change. -/
def modelAssembleLevel (st : SparseTable LevelRow) : RawLevel→Option LevelRow
  | .zero => some ⟨.zero,0⟩
  | .succ a => do
    let x ← TableLookup st a
    pure ⟨.succ x.tree,x.flags⟩
  | .max a b => do
    let x ← TableLookup st a; let y ← TableLookup st b
    pure ⟨.max x.tree y.tree,x.flags|||y.flags⟩
  | .imax a b => do
    let x ← TableLookup st a; let y ← TableLookup st b
    pure ⟨.imax x.tree y.tree,x.flags|||y.flags⟩
  | .param n => some ⟨.param n,1⟩
  | .mvar n => some ⟨.mvar n,2⟩

theorem exact_model_level (st : SparseTable LevelRow) (r : RawLevel) :
    assembleLevel st r=modelAssembleLevel st r := by
  cases r <;> simp [assembleLevel,modelAssembleLevel,level_zero_source,level_succ_source,
    level_max_source,level_imax_source,level_param_source,level_mvar_source]

def modelPublishLevel (st : SparseTable LevelRow) (id : Nat) (r : RawLevel) : Option (SparseTable LevelRow) := do
  if r.earlier id then
    let row ← modelAssembleLevel st r
    fill st id row
  else none

theorem exact_model_publish_level (st : SparseTable LevelRow) (id : Nat) (r : RawLevel) :
    publishLevel st id r=modelPublishLevel st id r := by
  simp [publishLevel,modelPublishLevel,exact_model_level]

def modelAssembleList (st : SparseTable LevelRow) (ids : List Nat) : Option LevelListRow := do
  let rows ← resolveList st ids
  some ⟨rows.map LevelRow.tree,(rows.map LevelRow.flags).foldl (·|||·) 0⟩

theorem exact_model_list (st : SparseTable LevelRow) (ids : List Nat) :
    assembleList st ids=modelAssembleList st ids := by
  simp [assembleList,modelAssembleList,list_flags_source]

def modelPublishList (levels : SparseTable LevelRow) (lists : SparseTable LevelListRow)
    (id : Nat) (ids : List Nat) : Option (SparseTable LevelListRow) := do
  let row ← modelAssembleList levels ids
  fill lists id row

theorem exact_model_publish_list (levels : SparseTable LevelRow) (lists : SparseTable LevelListRow)
    (id : Nat) (ids : List Nat) :
    publishList levels lists id ids=modelPublishList levels lists id ids := by
  simp [publishList,modelPublishList,exact_model_list]

def modelLevelStep (st : Tables) : Step→Option Tables
  | .level id r => do pure {st with levels:=← modelPublishLevel st.levels id r}
  | .list id r => do pure {st with lists:=← modelPublishList st.levels st.lists id r}

theorem exact_model_level_step (st : Tables) (s : Step) :
    step st s=modelLevelStep st s := by
  cases s <;> simp [step,modelLevelStep,exact_model_publish_level,exact_model_publish_list]

def modelAssembleBound (tables : Tables) (r : Raw BoundRow) : Option BoundRow := do
  let (raw,tree) ← resolve tables r
  pure ⟨tree,raw.assemble.packed⟩

theorem exact_model_bound (tables : Tables) (mode : Bool) (r : Raw BoundRow) :
    assembleBound tables mode r=modelAssembleBound tables r := by
  simp [assembleBound,modelAssembleBound,RustOther.all_source_assemble_exact]

def modelPublishBound (tables : Tables) (st : SparseTable BoundRow) (id : Nat)
    (r : Raw Nat) : Option (SparseTable BoundRow) := do
  if r.earlier id then
    let r' ← r.mapM (TableLookup st)
    let row ← modelAssembleBound tables r'
    fill st id row
  else none

theorem exact_model_publish_bound (tables : Tables) (st : SparseTable BoundRow) (id : Nat)
    (mode : Bool) (r : Raw Nat) :
    publishBound tables st id mode r=modelPublishBound tables st id r := by
  simp [publishBound,modelPublishBound,exact_model_bound]

def modelStep (st : Combined) : CombinedStep→Option Combined
  | .levelOrList s => do pure {st with tables:=← modelLevelStep st.tables s}
  | .expr id _ r => do pure {st with exprs:=← modelPublishBound st.tables st.exprs id r}

theorem exact_model_step (st : Combined) (s : CombinedStep) :
    combinedStep st s=modelStep st s := by
  cases s <;> simp [combinedStep,modelStep,exact_model_level_step,exact_model_publish_bound]

def modelReplay (st : Combined) : List CombinedStep→Option Combined
  | [] => some st
  | s::ss => do modelReplay (← modelStep st s) ss

theorem exact_model_replay (st : Combined) (ss : List CombinedStep) :
    combinedReplay st ss=modelReplay st ss := by
  induction ss generalizing st with
  | nil => rfl
  | cons s ss ih =>
    simp only [combinedReplay,modelReplay,exact_model_step]
    cases modelStep st s
    · rfl
    · exact ih _

/-- Replace source interpreter evaluation of the fixed guard by its
independently proved exact semantic Boolean. -/
def modelClosed (p : Packed) : Bool :=
  !(nativeHasMVar p) && !(nativeHasFVar p) && decide (nativeRange p=0)

theorem exact_model_closed (p : Packed) :
    RustClosed.executeClosed ExactClosed.checkRust true (some p)=some (modelClosed p) := by
  simp [RustClosed.executeClosed,RustClosed.actual_check_closed_parse,RustClosed.closedAst,
    RustClosed.executeCommands,RustClosed.evalGuard,RustWord.actual_mvar_semantics,RustWord.actual_fvar_semantics,
    RustWord.actual_range_semantics,RustWord.num,RustWord.bool,modelClosed]
  cases nativeHasMVar p <;> cases nativeHasFVar p <;> by_cases h : nativeRange p=0 <;> simp [h] <;> omega

def modelGate (expected : List Nat) (authorized : NamePath) (rows : List WRow) : Option Result := do
  if encodeRows rows=expected ∧ validHeader rows=true ∧ noAxioms rows=true then
    let cap := rows.length+1
    let names ← nameTable cap rows
    let t ← selectTarget names authorized rows
    let arena ← modelReplay (completeHoles cap cap cap) (projectRows rows)
    let ty ← TableLookup arena.exprs t.typeId
    let val ← TableLookup arena.exprs t.valueId
    if modelClosed ty.packed && modelClosed val.packed then some ⟨t,ty,val⟩ else none
  else none

theorem exact_model_gate (expected : List Nat) (authorized : NamePath) (rows : List WRow) :
    gate expected authorized rows=modelGate expected authorized rows := by
  simp [gate,modelGate,exact_model_replay,exact_model_closed]

#print axioms exact_model_replay
#print axioms exact_model_closed
#print axioms exact_model_gate
end RustByteGate
