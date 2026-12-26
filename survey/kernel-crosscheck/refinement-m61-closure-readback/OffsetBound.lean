import OrderBridge
import Session
namespace RustNorm
open KernelLevels RustLevelFlags SleanMetadata RustScope
set_option maxHeartbeats 8000000

def offsetDepth (l : Level) : Nat := (toOffset l).2

theorem offset_add (l : Level) (k : Nat) : (toOffset l k).2=offsetDepth l+k := by
  induction l generalizing k <;> simp [toOffset,offsetDepth]
  case succ a ih =>
    have h := ih (k+1)
    have h0 := ih 1
    omega

theorem offset_succ (l : Level) : offsetDepth (.succ l)=offsetDepth l+1 := by
  simpa [offsetDepth,toOffset] using offset_add l 1

def OffsetValid (st : SparseTable LevelRow) : Prop :=
  ∀ id r,TableLookup st id=some r→offsetDepth r.tree≤id

theorem empty_offset_valid (n : Nat) : OffsetValid (List.replicate n none) := by
  intro id r h
  have hv := table_lookup_valid _ (fun _ : LevelRow=>False) (empty_table_valid _ n) id r h
  cases hv

theorem assemble_offset_bound (st : SparseTable LevelRow) (id : Nat) (raw : RawLevel) (row : LevelRow)
    (inv : OffsetValid st) (he : raw.earlier id=true) (h : assembleLevel st raw=some row) :
    offsetDepth row.tree≤id := by
  cases raw <;> simp [assembleLevel,level_zero_source,level_succ_source,level_max_source,level_imax_source,
    level_param_source,level_mvar_source,Option.bind_eq_some_iff] at h
  case zero => subst row;simp [offsetDepth,toOffset]
  case succ a =>
    obtain ⟨r,hr,heq⟩ := h
    subst row
    have hb := inv a r hr
    simp [RawLevel.earlier] at he
    rw [offset_succ]
    omega
  case max a b =>
    obtain ⟨x,hx,y,hy,heq⟩ := h
    subst row;simp [offsetDepth,toOffset]
  case imax a b =>
    obtain ⟨x,hx,y,hy,heq⟩ := h
    subst row;simp [offsetDepth,toOffset]
  case param n => subst row;simp [offsetDepth,toOffset]
  case mvar n => subst row;simp [offsetDepth,toOffset]

theorem publish_offset_preserves (old next : SparseTable LevelRow) (id : Nat) (raw : RawLevel)
    (v : OffsetValid old) (h : publishLevel old id raw=some next) : OffsetValid next := by
  unfold publishLevel at h
  split at h
  · rename_i he
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨row,hr,hf⟩ := h
    intro j r hj
    by_cases eq : j=id
    · subst j
      have hnew := (fill_lookup_new old next id row hf).1
      have her := Option.some.inj (hnew.symm.trans hj)
      subst r
      exact assemble_offset_bound _ _ _ _ v he hr
    · rw [fill_lookup_same _ _ _ _ hf j eq] at hj
      exact v j r hj
  · cases h

theorem interleaved_offset_valid (st next : Tables) (v : OffsetValid st.levels) (op : RustLevelFlags.Step)
    (h : step st op=some next) : OffsetValid next.levels := by
  cases op <;> simp [step,Option.bind_eq_some_iff] at h
  case level id raw =>
    obtain ⟨new,hn,he⟩ := h
    subst next
    exact publish_offset_preserves _ _ _ _ v hn
  case list id ids =>
    obtain ⟨_,_,he⟩ := h
    subst next;exact v

theorem replay_offset_valid (st final : Tables) (ops : List RustLevelFlags.Step)
    (v : OffsetValid st.levels) (h : RustLevelFlags.replay st ops=some final) :
    OffsetValid final.levels := by
  induction ops generalizing st with
  | nil => simp [RustLevelFlags.replay] at h;subst final;exact v
  | cons op ops ih =>
    simp [RustLevelFlags.replay,Option.bind_eq_some_iff] at h
    obtain ⟨next,hn,ht⟩ := h
    exact ih next (interleaved_offset_valid _ _ v _ hn) ht

theorem reachable_offset_u32 (nl np : Nat) (final : Tables) (ops : List RustLevelFlags.Step)
    (h : RustLevelFlags.replay ⟨List.replicate nl none,List.replicate np none⟩ ops=some final)
    (i : Nat) (r : LevelRow) (hr : TableLookup final.levels i=some r) (hi : i<2^32) :
    offsetDepth r.tree<2^32 ∧ (UInt32.ofNat (offsetDepth r.tree)).toNat=offsetDepth r.tree := by
  have hv := replay_offset_valid _ _ _ (empty_offset_valid nl) h
  have hlt := Nat.lt_of_le_of_lt (hv i r hr) hi
  exact ⟨hlt,UInt32.toNat_ofNat_of_lt' hlt⟩

#print axioms offset_add
#print axioms offset_succ
#print axioms empty_offset_valid
#print axioms assemble_offset_bound
#print axioms publish_offset_preserves
#print axioms interleaved_offset_valid
#print axioms replay_offset_valid
#print axioms reachable_offset_u32
end RustNorm
