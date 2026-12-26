import SortRule
namespace RustCheck
open RustConst RustScope RustLevelFlags SleanMetadata KernelLevels Lean4Lean
set_option maxHeartbeats 8000000

theorem sort_facts (s : Session) (psId i : Nat) (memo : RustScope.Memo) (out : Level) (r : RustScope.Reach s)
    (h : runSort s psId i=some (memo,out)) :
    ∃ row,TableLookup s.db.levels i=some row ∧ out=.succ row.tree ∧
      hasLevel row.tree true=false ∧ Scoped s.db (psId,i) := by
  have rv := reach_valid r
  simp only [runSort,source_check_node] at h
  change ((TableLookup s.db.levels i).bind fun row =>
    if row.flags.testBit 1 then none else (checkLevel s.db s.memo false (psId,i)).bind fun next=>some (next,.succ row.tree))=some (memo,out) at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨row,hrow,hh⟩ := h
  split at hh
  · cases hh
  · rename_i noMeta
    rw [Option.bind_eq_some_iff] at hh
    obtain ⟨next,hn,he⟩ := hh
    cases he
    have vv := table_lookup_valid _ _ rv.1.1 _ _ hrow
    have hf : hasLevel row.tree true=false := by
      rw [←level_flags_exact row.tree true,←vv]
      exact Bool.eq_false_iff.mpr noMeta
    have sc := (check_sound _ _ _ _ rv.1.1 rv.2 hn).1
    exact ⟨row,hrow,rfl,hf,sc⟩

/-- Concrete independent checker judgment for Sort memo entries. It concerns
declaration checking only (queries explicitly vacuous) and actual valid
decoded level/parameter rows. General value-key/memory representation remains
a separate correspondence obligation. -/
def SortJudg (db : Db) (env : VEnv) (g : List VExpr) (q : Request) (i : Nat) (out : Level) : Prop :=
  ∀ row ls ps,TableLookup db.levels i=some row→
    TableLookup db.lists q.paramsId=some ls→paramNames ls.trees=some ps→q.query=false→
    ∃ v,translate ps row.tree=some v ∧ translate ps out=some (.succ v) ∧
      env.HasType ps.length g (.sort v) (.sort (.succ v))

theorem sort_fresh (s : Session) (q : Request) (i : Nat) (memo : RustScope.Memo)
    (out : Level) (env : VEnv) (g : List VExpr) (r : RustScope.Reach s)
    (_hq : q.query=false) (h : runSort s q.paramsId i=some (memo,out)) :
    ∃ row,TableLookup s.db.levels i=some row ∧ Fresh (SortJudg s.db env g) i out q (hasParam row.tree) false := by
  obtain ⟨row,hr,he,hm,hs⟩ := sort_facts _ _ _ _ _ r h
  refine ⟨row,hr,?_⟩
  intro later portable row' ls ps hr' hl hp hquery
  have er := Option.some.inj (hr.symm.trans hr')
  subst row'
  have scope : ∀ n∈params row.tree,n∈ps := by
    by_cases hsc : hasParam row.tree=true
    · have heq := (portable.2.1 hsc)
      rcases heq with htrue|eq
      · rw [hquery] at htrue;cases htrue
      · rw [eq] at hl
        exact scoped_readback _ _ _ _ _ _ hl hp hr hs
    · have hf : hasParam row.tree=false := Bool.eq_false_iff.mpr hsc
      rw [params_of_hasParam hf]
      simp
  obtain ⟨v,hv⟩ := translate_exists _ _ hm scope
  have wf := translated_wf _ _ _ hv
  exact ⟨v,hv,by simp [he,translate,hv],.sortDF wf wf rfl⟩

/-- Exact zero-list convention (native LevelsId::EMPTY) and checked level
scope exclude an observed scope mark at empty parameter ID. -/
theorem sort_empty_guard (s : Session) (q : Request) (i : Nat) (memo : RustScope.Memo) (out : Level)
    (row : LevelRow) (r : RustScope.Reach s) (hr : TableLookup s.db.levels i=some row)
    (zeroRead : ∀ ls,TableLookup s.db.lists 0=some ls→ls.trees=[])
    (h : runSort s q.paramsId i=some (memo,out)) :
    (hasParam row.tree=true→q.query=false→q.paramsId≠emptyTag) := by
  obtain ⟨rr,hrr,_,_,hs⟩ := sort_facts _ _ _ _ _ r h
  have er := Option.some.inj (hrr.symm.trans hr)
  subst rr
  intro hsc hq he
  have hsCopy := hs
  obtain ⟨names,level,hread,hscope⟩ := hs
  have hz : q.paramsId=0 := he
  rw [hz] at hread
  unfold readKey at hread
  cases hh : TableLookup s.db.lists 0 with
  | none => rw [hh] at hread;cases hread
  | some ls =>
    have ht := zeroRead ls hh
    have hp : paramNames ls.trees=some [] := by rw [ht];rfl
    have hh' : Scoped s.db (q.paramsId,i) := hsCopy
    have hf := scoped_empty_impossible s.db q.paramsId i ls row (by rw [hz];exact hh) hp hr hh'
    rw [hf] at hsc
    cases hsc

theorem sort_memo_admit (s : Session) (q : Request) (i : Nat) (memo : RustScope.Memo)
    (out : Level) (env : VEnv) (g : List VExpr) (c : TypeCache Level)
    (sr : RustScope.Reach s) (cr : RustCheck.Reach (SortJudg s.db env g) c) (hq : q.query=false)
    (zeroRead : ∀ ls,TableLookup s.db.lists 0=some ls→ls.trees=[])
    (h : runSort s q.paramsId i=some (memo,out)) :
    ∃ row,TableLookup s.db.levels i=some row ∧
      RustCheck.Reach (SortJudg s.db env g) (keep c i out q (hasParam row.tree) false) := by
  obtain ⟨row,hr,hf⟩ := sort_fresh _ _ _ _ _ _ _ sr hq h
  exact ⟨row,hr,.step cr i out q (hasParam row.tree) false hf
    (sort_empty_guard _ _ _ _ _ _ sr hr zeroRead h)⟩

#print axioms sort_facts
#print axioms sort_fresh
#print axioms sort_empty_guard
#print axioms sort_memo_admit
end RustCheck
