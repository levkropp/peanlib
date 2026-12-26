import Normalize
import RawReadback
namespace RustNorm
open KernelLevels RustCheck RustTypedReadback RustScope RustLevelFlags SleanMetadata Lean4Lean
set_option maxHeartbeats 8000000

def assignment (ps ns : List Nat) : Values :=
  ⟨fun p=>match ps.findIdx? (·==p) with | some i=>ns.getD i 0 | none=>0,fun _=>0⟩

theorem translated_eval (ps ns : List Nat) (l : Level) (v : VLevel)
    (h : translate ps l=some v) : l.eval (assignment ps ns)=v.eval ns := by
  induction l generalizing v with
  | zero => simp [translate] at h;subst v;rfl
  | mvar => cases h
  | param p =>
    simp [translate] at h
    obtain ⟨i,hi,he⟩ := h
    subst v
    simp [Level.eval,VLevel.eval,assignment,hi]
  | succ a ih =>
    simp [translate,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,he⟩ := h
    subst v
    simp [Level.eval,VLevel.eval,ih _ hx]
  | max a b ia ib =>
    simp [translate,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,he⟩ := h
    subst v
    simp [Level.eval,VLevel.eval,ia _ hx,ib _ hy]
  | imax a b ia ib =>
    simp [translate,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,he⟩ := h
    subst v
    simp [Level.eval,VLevel.eval,Lean.Nat.imax,ia _ hx,ib _ hy]

def SemEq (a b : Level) : Prop := ∀ ρ,a.eval ρ=b.eval ρ

theorem semantic_translation (ps : List Nat) (a b : Level) (x y : VLevel)
    (ha : translate ps a=some x) (hb : translate ps b=some y) (he : SemEq a b) :
    x≈y := by
  apply VLevel.equiv_def.mpr
  intro ns
  exact (translated_eval ps ns _ _ ha).symm.trans ((he (assignment ps ns)).trans (translated_eval ps ns _ _ hb))

theorem typed_sort_equiv (env : VEnv) (g : List VExpr) (ps : List Nat) (a b : Level)
    (x y : VLevel) (ha : translate ps a=some x) (hb : translate ps b=some y) (he : SemEq a b) :
    env.IsDefEq ps.length g (.sort x) (.sort y) (.sort (.succ x)) :=
  .sortDF (translated_wf _ _ _ ha) (translated_wf _ _ _ hb) (semantic_translation _ _ _ _ _ ha hb he)

abbrev EqMemo := Key→Option Bool
def emptyEq : EqMemo := fun _=>none

def pairKey (a b : Nat) : Key := if a≤b then (a,b) else (b,a)

def EqMemoValid (db : Db) (m : EqMemo) : Prop := ∀ a b,
    m (a,b)=some true →
    ∃ x y,TableLookup db.levels a=some x ∧ TableLookup db.levels b=some y ∧ SemEq x.tree y.tree

theorem empty_eq_valid (db : Db) : EqMemoValid db emptyEq := by intro a b h;cases h

def writeEq (m : EqMemo) (key : Key) (r : Bool) : EqMemo :=
  fun k=>if k=key then some r else m k

theorem pair_semantic_hit (db : Db) (m : EqMemo) (a b : Nat) (x y : LevelRow)
    (v : EqMemoValid db m) (ha : TableLookup db.levels a=some x) (hb : TableLookup db.levels b=some y)
    (h : m (pairKey a b)=some true) : SemEq x.tree y.tree := by
  unfold pairKey at h
  split at h
  · obtain ⟨xx,yy,hx,hy,he⟩ := v a b h
    have ex := Option.some.inj (hx.symm.trans ha)
    have ey := Option.some.inj (hy.symm.trans hb)
    subst xx;subst yy;exact he
  · obtain ⟨yy,xx,hy,hx,he⟩ := v b a h
    have ex := Option.some.inj (hx.symm.trans ha)
    have ey := Option.some.inj (hy.symm.trans hb)
    subst xx;subst yy;exact fun ρ=>(he ρ).symm

theorem write_eq_valid (db : Db) (m : EqMemo) (a b : Nat) (x y : LevelRow) (r : Bool)
    (v : EqMemoValid db m) (ha : TableLookup db.levels a=some x) (hb : TableLookup db.levels b=some y)
    (h : r=true→SemEq x.tree y.tree) : EqMemoValid db (writeEq m (pairKey a b) r) := by
  intro i j hm
  unfold writeEq at hm
  split at hm
  · rename_i he
    have hr := Option.some.inj hm
    have hs := h hr
    unfold pairKey at he
    split at he
    · cases he;exact ⟨x,y,ha,hb,hs⟩
    · cases he;exact ⟨y,x,hb,ha,fun ρ=>(hs ρ).symm⟩
  · exact v _ _ hm

/-- Actual Vk.level_equiv: identity, exact symmetric cache key, then parsed
LevelOps.level_equiv on normalized level trees. Checked logical level reads
are an explicit guard before native-style evaluation. -/
def levelCompare (sorter : Sorter) (db : Db) (m : EqMemo) (a b : Nat) : Option (EqMemo×Bool) := do
  let x ← TableLookup db.levels a
  let y ← TableLookup db.levels b
  if a=b then some (m,true) else
  match m (pairKey a b) with
  | some r => some (m,r)
  | none =>
    let r:=equivWith sorter x.tree y.tree
    some (writeEq m (pairKey a b) r,r)

theorem level_compare_sound (sorter : Sorter) (db : Db) (m next : EqMemo) (a b : Nat) (r : Bool)
    (v : EqMemoValid db m) (h : levelCompare sorter db m a b=some (next,r)) :
    EqMemoValid db next ∧ (r=true→∃ x y,TableLookup db.levels a=some x ∧
      TableLookup db.levels b=some y ∧ SemEq x.tree y.tree) := by
  change ((TableLookup db.levels a).bind fun x=>(TableLookup db.levels b).bind fun y=>
    if a=b then some (m,true) else match m (pairKey a b) with
      | some r=>some (m,r)
      | none=>some (writeEq m (pairKey a b) (equivWith sorter x.tree y.tree),equivWith sorter x.tree y.tree))=some (next,r) at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨x,hx,y,hy,hh⟩ := h
  split at hh
  · rename_i eq
    subst b
    cases hh
    have he := Option.some.inj (hx.symm.trans hy)
    subst y
    exact ⟨v,fun _=>⟨x,x,hx,hx,fun _=>rfl⟩⟩
  · split at hh
    · rename_i v' hc
      cases hh
      exact ⟨v,fun hr=>⟨x,y,hx,hy,pair_semantic_hit _ _ _ _ _ _ v hx hy (by rw [hr] at hc;exact hc)⟩⟩
    · cases hh
      have hs : equivWith sorter x.tree y.tree=true→SemEq x.tree y.tree := equiv_with_sound _ _ _
      exact ⟨write_eq_valid _ _ _ _ _ _ _ v hx hy hs,fun hr=>⟨x,y,hx,hy,hs hr⟩⟩

inductive EqReach (sorter : Sorter) (db : Db) : EqMemo→Prop where
  | start : EqReach sorter db emptyEq
  | next {m next : EqMemo} {a b : Nat} {r : Bool}
      (h : EqReach sorter db m) (step : levelCompare sorter db m a b=some (next,r)) : EqReach sorter db next

theorem reach_eq_valid (sorter : Sorter) (db : Db) {m : EqMemo} (h : EqReach sorter db m) :
    EqMemoValid db m := by
  induction h
  case start => exact empty_eq_valid _
  case next h step ih => exact (level_compare_sound _ _ _ _ _ _ _ ih step).1

theorem actual_sort_quick_typed (sorter : Sorter) (db : Db) (m next : EqMemo) (a b : Nat)
    (x y : LevelRow) (ps : List Nat) (u v : VLevel) (env : VEnv) (g : List VExpr)
    (reach : EqReach sorter db m) (ha : TableLookup db.levels a=some x) (hb : TableLookup db.levels b=some y)
    (hu : translate ps x.tree=some u) (hv : translate ps y.tree=some v)
    (h : levelCompare sorter db m a b=some (next,true)) :
    env.IsDefEq ps.length g (.sort u) (.sort v) (.sort (.succ u)) ∧ EqReach sorter db next := by
  have hh := level_compare_sound _ _ _ _ _ _ _ (reach_eq_valid _ _ reach) h
  obtain ⟨x',y',hx,hy,he⟩ := hh.2 rfl
  have ex := Option.some.inj (hx.symm.trans ha)
  have ey := Option.some.inj (hy.symm.trans hb)
  subst x';subst y'
  exact ⟨typed_sort_equiv _ _ _ _ _ _ _ hu hv he,.next reach h⟩

#print axioms translated_eval
#print axioms semantic_translation
#print axioms typed_sort_equiv
#print axioms empty_eq_valid
#print axioms pair_semantic_hit
#print axioms write_eq_valid
#print axioms level_compare_sound
#print axioms reach_eq_valid
#print axioms actual_sort_quick_typed
end RustNorm
