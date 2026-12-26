import Memo
import Lean4Lean.Theory.Typing.Basic

namespace RustCheck
open RustConst RustScope RustLevelFlags SleanMetadata KernelLevels
open Lean4Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem source_check_node : parseCommented ExactCheck.checkNode CheckGrammar.checkNode=true := by rfl

/-- Independent conversion of actual named universe trees into Lean4Lean's
de Bruijn-indexed param representation. No metas or unknown names admitted. -/
def translate (ps : List Nat) : Level→Option VLevel
  | .zero => some .zero
  | .param p => (ps.findIdx? (· == p)).map VLevel.param
  | .mvar _ => none
  | .succ a => do pure (.succ (← translate ps a))
  | .max a b => do pure (.max (← translate ps a) (← translate ps b))
  | .imax a b => do pure (.imax (← translate ps a) (← translate ps b))

theorem translated_wf (ps : List Nat) (l : Level) (v : VLevel) (h : translate ps l=some v) : v.WF ps.length := by
  induction l generalizing v with
  | zero => simp [translate] at h; subst v;trivial
  | mvar => cases h
  | param p =>
    simp [translate] at h
    obtain ⟨i,hi,he⟩ := h
    subst v
    exact (List.findIdx?_eq_some_iff_getElem.mp hi).1
  | succ a ih =>
    simp [translate,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,he⟩ := h
    subst v
    exact ih x hx
  | max a b ia ib =>
    simp [translate,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,he⟩ := h
    subst v
    exact ⟨ia _ hx,ib _ hy⟩
  | imax a b ia ib =>
    simp [translate,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,he⟩ := h
    subst v
    exact ⟨ia _ hx,ib _ hy⟩

theorem translate_exists (ps : List Nat) (l : Level)
    (hm : hasLevel l true=false) (hs : ∀ n∈params l,n∈ps) : ∃ v,translate ps l=some v := by
  induction l with
  | zero => exact ⟨.zero,rfl⟩
  | mvar n => simp [hasLevel] at hm
  | param p =>
    have hp := hs p (by simp [params])
    cases hi : ps.findIdx? (·==p) with
    | none => have hh := List.findIdx?_eq_none_iff.mp hi; have hf := hh p hp; simp at hf
    | some i => exact ⟨.param i,by simp [translate,hi]⟩
  | succ a ih =>
    obtain ⟨v,hv⟩ := ih hm hs
    exact ⟨.succ v,by simp [translate,hv]⟩
  | max a b ia ib =>
    simp only [hasLevel,Bool.or_eq_false_iff] at hm
    obtain ⟨x,hx⟩ := ia hm.1 (fun n hn=>hs n (by simp [params,hn]))
    obtain ⟨y,hy⟩ := ib hm.2 (fun n hn=>hs n (by simp [params,hn]))
    exact ⟨.max x y,by simp [translate,hx,hy]⟩
  | imax a b ia ib =>
    simp only [hasLevel,Bool.or_eq_false_iff] at hm
    obtain ⟨x,hx⟩ := ia hm.1 (fun n hn=>hs n (by simp [params,hn]))
    obtain ⟨y,hy⟩ := ib hm.2 (fun n hn=>hs n (by simp [params,hn]))
    exact ⟨.imax x y,by simp [translate,hx,hy]⟩

/-- Actual Sort arm's successful sequence: check_level, mk_succ, mk_sort.
The extra genuine-meta rejection is the closed-declaration metadata gate;
standalone query mode is not part of the statement. -/
def runSort (s : Session) (psId i : Nat) : Option (Memo×Level) := do
  if !parseCommented ExactCheck.checkNode CheckGrammar.checkNode then none else
  let row ← TableLookup s.db.levels i
  if row.flags.testBit 1 then none else
  let next ← checkLevel s.db s.memo false (psId,i)
  some (next,.succ row.tree)

theorem actual_sort_typed (s : Session) (psId i : Nat) (memo : Memo) (out : Level)
    (ps : List Nat) (env : VEnv) (g : List VExpr) (r : RustScope.Reach s)
    (hb : beginDecl s.db.lists psId ps=some psId) (h : runSort s psId i=some (memo,out)) :
    ∃ row v,TableLookup s.db.levels i=some row ∧ out=.succ row.tree ∧
       translate ps row.tree=some v ∧ translate ps out=some (.succ v) ∧
       env.HasType ps.length g (.sort v) (.sort (.succ v)) := by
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
    obtain ⟨ls,hls,hp⟩ := begin_exact _ _ _ hb
    have hs := scoped_readback s.db psId i ps ls row hls hp hrow sc
    obtain ⟨v,hv⟩ := translate_exists ps row.tree hf hs
    have wf := translated_wf _ _ _ hv
    exact ⟨row,v,hrow,rfl,hv,by simp [translate,hv],.sortDF wf wf rfl⟩

#print axioms source_check_node
#print axioms translated_wf
#print axioms translate_exists
#print axioms actual_sort_typed
end RustCheck
