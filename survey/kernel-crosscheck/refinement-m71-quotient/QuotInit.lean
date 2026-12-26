import EqMeta
namespace RustQuot
open RustInd RustByteGate CanonicalJson RustTypedReadback RustLevelFlags SleanMetadata Lean4Lean RustApp RustIota RestrictedDependent QuotFixture
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Restricted exact primitive package initialization requires the
authenticated Eq and refl metadata, complete four-kind source order, and
independently checked generated signature and computation schemas. This
does not validate arbitrary exported indexed Eq recursor generation. -/
def sourceInitQuot (eq : IndVal) (refl : CtorVal) (qs : List QDecl) : Option VEnv :=
  if parseApp ExactQuot.checkEqRust QuotGrammar.checkEqRust && eqReady eq refl then
    (checkQuotSequence [] qs).bind fun actual=>
      if actual=package then checkedQuot else none
  else none

theorem source_init_quot_sound (eq : IndVal) (refl : CtorVal) (qs : List QDecl) (env : VEnv)
    (h : sourceInitQuot eq refl qs=some env) :
    eq=eqMeta ∧ refl=reflMeta ∧
    checkQuotSequence [] qs=some package ∧ env.Ordered ∧
    env.defeqs liftSchema ∧ env.defeqs indSchema := by
  simp only [sourceInitQuot,source_quot_eq_check,Bool.true_and] at h
  split at h
  · rename_i he
    simp [eqReady] at he
    obtain ⟨heq,href⟩ := he
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨actual,ha,hh⟩ := h
    split at hh
    · rename_i he
      subst actual
      exact ⟨heq,href,ha,checked_quot_ordered _ hh,
        checked_quot_schema _ _ hh (by simp),checked_quot_schema _ _ hh (by simp)⟩
    · cases hh
  · cases h

theorem actual_quot_init : sourceInitQuot eqMeta reflMeta package=some quotEnv := by
  simp [sourceInitQuot,source_quot_eq_check,actual_eq_ready,actual_package_check,actual_quot_env]

theorem invalid_eq_guard : sourceInitQuot {eqMeta with ctors:=[]} reflMeta package=none := by
  simp only [sourceInitQuot,source_quot_eq_check,Bool.true_and]
  have h : eqReady {eqMeta with ctors:=[]} reflMeta=false := by decide
  rw [h]
  rfl

/-- Byte authorized source rows, with the separately checked concrete
names, levels and raw table tied to the authenticated export. -/
def initFromRows (expected : List Nat) (rows : List WRow) (t : IndTables) : Option VEnv :=
  if encodeRows rows=expected ∧ validHeader rows=true ∧ noAxioms rows=true then
    (eqHead t rows).bind fun (eq,refl)=>
    ((rows.filterMap quotEntry).mapM (decodeQ t)).bind fun qs=>
    sourceInitQuot eq refl qs
  else none

theorem init_from_rows_sound (expected : List Nat) (rows : List WRow) (t : IndTables) (env : VEnv)
    (h : initFromRows expected rows t=some env) :
    encodeRows rows=expected ∧ noAxioms rows=true ∧ env.Ordered ∧
    env.defeqs liftSchema ∧ env.defeqs indSchema := by
  unfold initFromRows at h
  split at h
  · rename_i hb
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨eq,refl⟩,he,hh⟩ := h
    rw [Option.bind_eq_some_iff] at hh
    obtain ⟨qs,hq,hi⟩ := hh
    have ⟨_,_,_,ho,hl,hr⟩ := source_init_quot_sound _ _ _ _ hi
    exact ⟨hb.1,hb.2.2,ho,hl,hr⟩
  · cases h

theorem init_rows_compose (expected : List Nat) (rows : List WRow) (t : IndTables) (env : VEnv)
    (eq : IndVal) (refl : CtorVal) (qs : List QDecl)
    (hb : encodeRows rows=expected ∧ validHeader rows=true ∧ noAxioms rows=true)
    (he : eqHead t rows=some (eq,refl))
    (hq : (rows.filterMap quotEntry).mapM (decodeQ t)=some qs)
    (hi : sourceInitQuot eq refl qs=some env) :
    initFromRows expected rows t=some env := by
  unfold initFromRows
  rw [if_pos hb,he]
  change (((rows.filterMap quotEntry).mapM (decodeQ t)).bind fun qs=>sourceInitQuot eq refl qs)=some env
  rw [hq]
  exact hi

theorem actual_quot_header : validHeader quotRows=true ∧ noAxioms quotRows=true := by decide

theorem actual_quot_byte_init : initFromRows quotBytes quotRows packageTable=some quotEnv :=
  init_rows_compose _ _ _ _ _ _ _
    ⟨actual_quot_bytes,actual_quot_header⟩ actual_eq_head actual_quot_package_decoded actual_quot_init

def readQTables (rows : List WRow) : Option IndTables :=
  (nameTable 26 rows).bind fun names=>
  (replayLevels (List.replicate 4 none) (levelEntries rows)).bind fun levels=>
  (readRaw names levels raw0 rows).map fun raw=>⟨names,raw⟩

theorem read_q_tables_compose (rows : List WRow) (names : NameTable) (levels : SparseTable LevelRow)
    (raw : RawTable) (hn : nameTable 26 rows=some names)
    (hl : replayLevels (List.replicate 4 none) (levelEntries rows)=some levels)
    (hr : readRaw names levels raw0 rows=some raw) :
    readQTables rows=some ⟨names,raw⟩ := by
  unfold readQTables
  rw [hn]
  change ((replayLevels (List.replicate 4 none) (levelEntries rows)).bind fun lev=>
    (readRaw names lev raw0 rows).map fun raw=>IndTables.mk names raw)=some (IndTables.mk names raw)
  rw [hl]
  change (readRaw names levels raw0 rows).map (fun raw=>IndTables.mk names raw)=some ⟨names,raw⟩
  rw [hr]
  rfl

theorem actual_q_tables : readQTables quotRows=some packageTable :=
  read_q_tables_compose _ _ _ _ actual_quot_names actual_quot_levels actual_quot_raw

def initBoundRows (expected : List Nat) (rows : List WRow) : Option VEnv :=
  (readQTables rows).bind (initFromRows expected rows)

theorem bound_quot_init_sound (expected : List Nat) (rows : List WRow) (env : VEnv)
    (h : initBoundRows expected rows=some env) :
    encodeRows rows=expected ∧ noAxioms rows=true ∧ env.Ordered ∧
    env.defeqs liftSchema ∧ env.defeqs indSchema := by
  unfold initBoundRows at h
  obtain ⟨t,ht,hi⟩ := Option.bind_eq_some_iff.mp h
  exact init_from_rows_sound _ _ _ _ hi

theorem init_bound_compose (expected : List Nat) (rows : List WRow) (t : IndTables) (env : VEnv)
    (ht : readQTables rows=some t) (hi : initFromRows expected rows t=some env) :
    initBoundRows expected rows=some env := by
  unfold initBoundRows;rw [ht];exact hi

theorem actual_bound_quot_init : initBoundRows quotBytes quotRows=some quotEnv :=
  init_bound_compose _ _ _ _ actual_q_tables actual_quot_byte_init

#print axioms actual_q_tables
#print axioms bound_quot_init_sound
#print axioms actual_bound_quot_init
#print axioms source_init_quot_sound
#print axioms actual_quot_init
#print axioms invalid_eq_guard
#print axioms init_from_rows_sound
#print axioms actual_quot_byte_init
end RustQuot
