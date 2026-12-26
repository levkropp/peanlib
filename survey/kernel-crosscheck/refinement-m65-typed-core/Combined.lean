import LevelTables
import FullBuilder
namespace RustLevelFlags
open SleanMetadata KernelLevels RustOther
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unnecessarySimpa false

/-- Independent expression tree retains the actual universe trees/lists,
rather than accepting arbitrary bit values attached to sort/const. -/
inductive RichExpr where
  | bvar (i : Nat)
  | fvar (owned : Bool)
  | mvar
  | sort (u : Level)
  | const (us : List Level)
  | app (f a : RichExpr)
  | lam (dom body : RichExpr)
  | pi (dom body : RichExpr)
  | letE (dom val body : RichExpr)
  | natLit
  | strLit
  | mdata (e : RichExpr)
  | proj (e : RichExpr)

def project : RichExpr→E
  | .bvar i => .bvar i
  | .fvar own => .fvar own
  | .mvar => .mvar
  | .sort l => .sort (bitsOf l)
  | .const ls => .const (listBitsOf ls)
  | .app a b => .app (project a) (project b)
  | .lam a b => .lam (project a) (project b)
  | .pi a b => .pi (project a) (project b)
  | .letE a b c => .letE (project a) (project b) (project c)
  | .natLit => .natLit
  | .strLit => .strLit
  | .mdata a => .mdata (project a)
  | .proj a => .proj (project a)

def genuineLevelMeta : RichExpr→Bool
  | .sort l => hasLevel l true
  | .const ls => ls.any (fun l => hasLevel l true)
  | .app a b | .lam a b | .pi a b => genuineLevelMeta a || genuineLevelMeta b
  | .letE a b c => genuineLevelMeta a || genuineLevelMeta b || genuineLevelMeta c
  | .mdata a | .proj a => genuineLevelMeta a
  | _ => false

theorem genuine_level_meta_exact (e : RichExpr) :
    contains (project e) .levelMVar=genuineLevelMeta e := by
  have hm : (Feature.levelMVar == Feature.levelParam)=false := by decide
  induction e <;> simp [project,contains,genuineLevelMeta, *]
  · exact level_flags_exact _ true
  · exact level_list_flags_exact _ true

structure BoundRow where
  tree : RichExpr
  packed : Packed

def BoundRow.Valid (r : BoundRow) : Prop := r.packed=build (project r.tree)
def BoundRow.row (r : BoundRow) : Row := ⟨project r.tree,r.packed⟩

/-- Resolve actual semantic sort LevelId / const LevelsId through checked
level and list tables. Other rows use previously published expression children.
The mathematical RichExpr retains their real decoded universe trees. -/
def resolve (tables : Tables) : Raw BoundRow→Option (Raw Row×RichExpr)
  | .bvar i => some (.bvar i,.bvar i)
  | .fvar own => some (.fvar own,.fvar own)
  | .mvar => some (.mvar,.mvar)
  | .sort id => do
    let row ← TableLookup tables.levels id
    some (.sort row.flags,.sort row.tree)
  | .const id => do
    let row ← TableLookup tables.lists id
    some (.const row.flags,.const row.trees)
  | .app a b => some (.app a.row b.row,.app a.tree b.tree)
  | .lam a b => some (.lam a.row b.row,.lam a.tree b.tree)
  | .pi a b => some (.pi a.row b.row,.pi a.tree b.tree)
  | .letE a b c => some (.letE a.row b.row c.row,.letE a.tree b.tree c.tree)
  | .natLit => some (.natLit,.natLit)
  | .strLit => some (.strLit,.strLit)
  | .mdata a => some (.mdata a.row,.mdata a.tree)
  | .proj a => some (.proj a.row,.proj a.tree)

theorem resolved_valid (tables : Tables) (hv : tables.Valid) (r : Raw BoundRow)
    (children : r.all BoundRow.Valid) (raw : Raw Row) (tree : RichExpr)
    (h : resolve tables r=some (raw,tree)) :
    raw.all Row.Valid ∧ raw.assemble.tree=project tree := by
  cases r <;> simp [resolve,Option.bind_eq_some_iff] at h
  all_goals try (
    rcases h with ⟨rfl,rfl⟩
    exact ⟨by simpa [Raw.all,Row.Valid,BoundRow.row,BoundRow.Valid] using children,rfl⟩)
  case sort id =>
    obtain ⟨r,hr,he1,he2⟩ := h
    subst raw; subst tree
    have hp := table_lookup_valid tables.levels _ hv.1 id r hr
    exact ⟨True.intro,by simp [Raw.assemble,project,LevelRow.Valid] at hp ⊢;rw [hp]⟩
  case const id =>
    obtain ⟨r,hr,he1,he2⟩ := h
    subst raw; subst tree
    have hp := table_lookup_valid tables.lists _ hv.2 id r hr
    exact ⟨True.intro,by simp [Raw.assemble,project,LevelListRow.Valid] at hp ⊢;rw [hp]⟩

def assembleBound (tables : Tables) (mode : Bool) (r : Raw BoundRow) : Option BoundRow := do
  let (raw,tree) ← resolve tables r
  let row ← fullAssemble mode raw
  pure ⟨tree,row.packed⟩

theorem assembled_bound_valid (tables : Tables) (hv : tables.Valid) (mode : Bool) (r : Raw BoundRow)
    (hchild : r.all BoundRow.Valid) (row : BoundRow) (h : assembleBound tables mode r=some row) :
    row.Valid := by
  unfold assembleBound at h
  simp [Option.bind_eq_some_iff,all_source_assemble_exact] at h
  obtain ⟨raw,tree,hr,he⟩ := h
  subst row
  have ⟨hraw,htree⟩ := resolved_valid tables hv r hchild raw tree hr
  have hh := assemble_valid raw hraw
  unfold Row.Valid BoundRow.Valid at *
  rw [← htree]
  exact hh

def publishBound (tables : Tables) (st : SparseTable BoundRow) (id : Nat) (mode : Bool)
    (r : Raw Nat) : Option (SparseTable BoundRow) := do
  if r.earlier id then
    let r' ← r.mapM (TableLookup st)
    let row ← assembleBound tables mode r'
    fill st id row
  else none

theorem publish_bound_preserves (tables : Tables) (hv : tables.Valid)
    (st next : SparseTable BoundRow) (inv : TableValid BoundRow.Valid st)
    (id : Nat) (mode : Bool) (r : Raw Nat) (h : publishBound tables st id mode r=some next) :
    TableValid BoundRow.Valid next := by
  unfold publishBound at h
  split at h
  · simp [Option.bind_eq_some_iff] at h
    obtain ⟨rr,hr,row,ha,hf⟩ := h
    have hc := mapM_valid r (TableLookup st) BoundRow.Valid (table_lookup_valid st _ inv) rr hr
    exact fill_preserves st next id row _ inv (assembled_bound_valid tables hv mode rr hc row ha) hf
  · cases h

structure Combined where
  tables : Tables
  exprs : SparseTable BoundRow

def Combined.Valid (st : Combined) : Prop := st.tables.Valid ∧ TableValid BoundRow.Valid st.exprs

inductive CombinedStep where
  | levelOrList (s : Step)
  | expr (id : Nat) (mode : Bool) (r : Raw Nat)

def combinedStep (st : Combined) : CombinedStep→Option Combined
  | .levelOrList s => do pure {st with tables:=← step st.tables s}
  | .expr id mode r => do pure {st with exprs:=← publishBound st.tables st.exprs id mode r}

theorem combined_step_preserves (st next : Combined) (inv : st.Valid) (s : CombinedStep)
    (h : combinedStep st s=some next) : next.Valid := by
  cases s <;> simp [combinedStep,Option.bind_eq_some_iff] at h
  case levelOrList s =>
    obtain ⟨ts,ht,he⟩ := h
    subst next
    exact ⟨step_preserves _ _ inv.1 s ht,inv.2⟩
  case expr id mode r =>
    obtain ⟨es,hs,he⟩ := h
    subst next
    exact ⟨inv.1,publish_bound_preserves _ inv.1 _ _ inv.2 id mode r hs⟩

def combinedReplay (st : Combined) : List CombinedStep→Option Combined
  | [] => some st
  | s::ss => do combinedReplay (← combinedStep st s) ss

theorem combined_replay_preserves (st final : Combined) (inv : st.Valid) (ss : List CombinedStep)
    (h : combinedReplay st ss=some final) : final.Valid := by
  induction ss generalizing st with
  | nil => simp [combinedReplay] at h;subst final;exact inv
  | cons s ss ih =>
    simp [combinedReplay,Option.bind_eq_some_iff] at h
    obtain ⟨next,hn,hr⟩ := h
    exact ih next (combined_step_preserves st next inv s hn) hr

def completeHoles (lids listids eids : Nat) : Combined :=
  ⟨allHoles lids listids,List.replicate eids none⟩

theorem combined_replay_established (lids listids eids : Nat) (final : Combined) (ss : List CombinedStep)
    (h : combinedReplay (completeHoles lids listids eids) ss=some final) : final.Valid :=
  combined_replay_preserves _ _ ⟨⟨empty_table_valid _ _,empty_table_valid _ _⟩,empty_table_valid _ _⟩ ss h

/-- The actual parsed source metadata closure gate over the full logical
publication chain now establishes absence of *genuine decoded universe metas*,
not merely an arbitrary caller-provided sort/const flag bit. No per-row
readback hypothesis in the theorem interface. Concrete Rust runtime/source
state correspondence is still deliberately outside this mathematical model. -/
theorem actual_full_closed_genuine (lids listids eids : Nat) (final : Combined)
    (ss : List CombinedStep) (h : combinedReplay (completeHoles lids listids eids) ss=some final)
    (id : Nat) (row : BoundRow) (hr : TableLookup final.exprs id=some row)
    (accepted : RustClosed.executeClosed ExactClosed.checkRust true (some row.packed)=some true) :
    ScopedAt (project row.tree) 0 ∧ contains (project row.tree) .fvar=false ∧
      contains (project row.tree) .exprMVar=false ∧ genuineLevelMeta row.tree=false := by
  have hv := table_lookup_valid final.exprs _ (combined_replay_established lids listids eids final ss h).2 id row hr
  unfold BoundRow.Valid at hv
  rw [hv] at accepted
  obtain ⟨hs,hf,hm,hl⟩ := RustClosed.source_closed_accept_semantic (project row.tree) accepted
  rw [genuine_level_meta_exact] at hl
  exact ⟨hs,hf,hm,hl⟩

#print axioms genuine_level_meta_exact
#print axioms resolved_valid
#print axioms assembled_bound_valid
#print axioms combined_step_preserves
#print axioms combined_replay_established
#print axioms actual_full_closed_genuine
end RustLevelFlags
