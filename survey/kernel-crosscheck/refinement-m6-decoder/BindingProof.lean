import Lean
import BindingModel
namespace DecoderBinding

-- Source-tied Table.push abstracting Rust's exact Vec/HashSet/HashMap operations
-- by list membership and positional lookup. An internal ID is a natural number
-- below Rust's typed ID bound.
theorem append_id_exact {ids out : List Nat} {i v : Nat}
    (h : appendId ids i v = some out) (nd : ids.Nodup) :
    i = ids.length ∧ v ∉ ids ∧ out = ids ++ [v] ∧ out.Nodup :=
  by
    unfold appendId at h
    split at h
    next q =>
      have e := Option.some.inj h.symm
      refine ⟨q.1,q.2,e,?_⟩
      rw [e,List.nodup_append]
      refine ⟨nd,by simp,?_⟩
      intro a ha b hb
      simp at hb
      exact fun eq => q.2 (hb ▸ eq ▸ ha)
    next => contradiction

theorem append_old_lookup {ids out : List Nat} {i v j : Nat}
    (h : appendId ids i v = some out) (nd : ids.Nodup) (hj : j < ids.length) :
    out[j]? = ids[j]? := by
  rw [(append_id_exact h nd).2.2.1,List.getElem?_append_left hj]

theorem append_new_lookup {ids out : List Nat} {i v : Nat}
    (h : appendId ids i v = some out) (nd : ids.Nodup) :
    out[i]? = some v := by
  obtain ⟨hi,_,he,_⟩ := append_id_exact h nd
  rw [he,hi,List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem inverse_unique {ids : List Nat} (nd : ids.Nodup)
    {i j v : Nat} (hi : i < ids.length) (h1 : ids[i]? = some v)
    (h2 : ids[j]? = some v) : i = j :=
  (List.getElem?_inj hi nd).mp (h1.trans h2.symm)

-- The exact readback gate abstracts the source's checked-length zipped loops.
-- Each row's equality is whole data, not a fingerprint or cached hash.
theorem readback_lengths {α : Type} [DecidableEq α] {actual : Nat → Option α}
    {ids : List Nat} {rows : List α} (h : readback actual ids rows = true) :
    ids.length = rows.length := by
  induction ids generalizing rows with
  | nil => cases rows <;> simp [readback] at h ⊢
  | cons i is ih =>
    cases rows with
    | nil => simp [readback] at h
    | cons r rs =>
      simp only [readback,Bool.and_eq_true] at h
      simp [ih h.2]

theorem readback_exact {α : Type} [DecidableEq α] {actual : Nat → Option α}
    {ids : List Nat} {rows : List α} (h : readback actual ids rows = true)
    {j key : Nat} {row : α} (hk : ids[j]? = some key) (hr : rows[j]? = some row) :
    actual key = some row := by
  induction ids generalizing rows j with
  | nil => simp at hk
  | cons i is ih =>
    cases rows with
    | nil => simp at hr
    | cons r rs =>
      simp only [readback,Bool.and_eq_true] at h
      cases j with
      | zero =>
        simp at hk hr
        subst key
        subst row
        exact of_decide_eq_true h.1
      | succ j =>
        exact ih h.2 (by simpa using hk) (by simpa using hr)

theorem allocated_exact {ids live : List Nat} (h : allocatedExact ids live = true) :
    ∀ x, x ∈ ids ↔ x ∈ live := by
  simp only [allocatedExact,Bool.and_eq_true] at h
  intro x
  exact ⟨fun hx => by simpa using List.all_eq_true.mp h.1 x hx,
    fun hx => by simpa using List.all_eq_true.mp h.2 x hx⟩

-- All expression fields are split into typed references and unchanged scalar
-- data. For the Rust adapter that scalar data includes constructor tag,
-- binder info / nondep, indices, literal bytes and independent flags/range.
structure Row where
  names : List Nat
  levels : List Nat
  children : List Nat
  payload : List Nat
  declRefs : List Nat
  deriving DecidableEq, Repr

structure Ids where
  name : Nat → Nat
  level : Nat → Nat
  expr : Nat → Nat

def Row.transport (r : Row) (m : Ids) : Row :=
  ⟨r.names.map m.name,r.levels.map m.level,r.children.map m.expr,r.payload,r.declRefs.map m.name⟩

theorem bound_readback_row {m : Ids} {source : List Row} {actual : Nat → Option Row}
    {actualIds live : List Nat}
    (check : readback actual actualIds (source.map (fun r => r.transport m)) = true)
    (alloc : allocatedExact actualIds live = true)
    (corresponds : ∀ i r, source[i]? = some r → actualIds[i]? = some (m.expr i))
    {i r} (hr : source[i]? = some r) :
    actual (m.expr i) = some (r.transport m) ∧ m.expr i ∈ live := by
  have hi := corresponds i r hr
  have hm : (source.map (fun r => r.transport m))[i]? = some (r.transport m) := by simp [hr]
  exact ⟨readback_exact check hi hm,(allocated_exact alloc _).mp (List.mem_of_getElem? hi)⟩

inductive Reach (read : Nat → Option Row) (root : Nat) : Nat → Prop
  | root : Reach read root root
  | child : Reach read root a → read a = some row → b ∈ row.children → Reach read root b

/-- Local exact readback is sufficient for arbitrarily deep reachability,
not just tested or bounded-depth expressions. -/
theorem reach_transport {m : Ids} {src actual : Nat → Option Row}
    (bound : ∀ i r, src i = some r → actual (m.expr i) = some (r.transport m))
    {root i} (h : Reach src root i) :
    Reach actual (m.expr root) (m.expr i) := by
  induction h with
  | root => exact .root
  | child _ hr hc ih =>
    apply Reach.child ih (bound _ _ hr)
    exact List.mem_map.mpr ⟨_,hc,rfl⟩

theorem reach_reflect {m : Ids} {src actual : Nat → Option Row}
    (bound : ∀ i r, src i = some r → actual (m.expr i) = some (r.transport m))
    (childDefined : ∀ i r c, src i = some r → c ∈ r.children → ∃ q, src c = some q)
    {root rr} (rootDefined : src root = some rr)
    {j} (h : Reach actual (m.expr root) j) :
    ∃ i, Reach src root i ∧ j = m.expr i ∧ ∃ r, src i = some r := by
  induction h with
  | root => exact ⟨root,.root,rfl,rr,rootDefined⟩
  | child _ ha hc ih =>
    obtain ⟨i,hi,e,r,hr⟩ := ih
    rw [e,bound i r hr] at ha
    obtain rfl := Option.some.inj ha
    obtain ⟨c,hc',eqc⟩ := List.mem_map.mp hc
    obtain ⟨rc,hrc⟩ := childDefined i r c hr hc'
    exact ⟨c,.child hi hr hc',eqc.symm,rc,hrc⟩

/-- Name references on every reachable actual node are exactly transported
source references. This joins the M4 closure result: approved real names
cannot be substituted for a different serialized structural name. -/
theorem reachable_name_reflect {m : Ids} {src actual : Nat → Option Row}
    (bound : ∀ i r, src i = some r → actual (m.expr i) = some (r.transport m))
    (childDefined : ∀ i r c, src i = some r → c ∈ r.children → ∃ q, src c = some q)
    {root rr} (rootDefined : src root = some rr)
    {j ar n} (h : Reach actual (m.expr root) j) (ha : actual j = some ar) (hn : n ∈ ar.declRefs) :
    ∃ i r sn, Reach src root i ∧ src i = some r ∧ sn ∈ r.declRefs ∧ m.name sn = n := by
  obtain ⟨i,hi,e,r,hr⟩ := reach_reflect bound childDefined rootDefined h
  rw [e,bound _ _ hr] at ha
  obtain rfl := Option.some.inj ha
  obtain ⟨sn,hm,eqn⟩ := List.mem_map.mp hn
  exact ⟨i,r,sn,hi,hr,hm,eqn⟩

theorem reflect_declared_names {m : Nat → Nat} (inj : ∀ a b, m a = m b → a = b)
    {n : Nat} {declared : List Nat} (h : m n ∈ declared.map m) :
    n ∈ declared := by
  obtain ⟨j,hj,he⟩ := List.mem_map.mp h
  have e := inj j n he
  rwa [e] at hj

-- Full declaration round-trip: all names, expression roots and non-ID
-- payload are preserved. Rust's actual DRec.map is pinned exhaustively,
-- including inductive/ctor/recursor metadata and rule RHSs.
structure DeclRow where
  names : List Nat
  roots : List Nat
  payload : List Nat
  deriving DecidableEq, Repr

def DeclRow.transport (d : DeclRow) (nm ex : Nat → Nat) : DeclRow :=
  ⟨d.names.map nm,d.roots.map ex,d.payload⟩

private theorem list_roundtrip (a b : Nat → Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, a (b x) = x) :
    (xs.map b).map a = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [h x (by simp)]
    congr
    exact ih (fun y hy => h y (by simp [hy]))

theorem declaration_roundtrip_exact {actual source : DeclRow} {nm ex invN invE : Nat → Nat}
    (namesBound : ∀ x ∈ actual.names, nm (invN x) = x)
    (rootsBound : ∀ x ∈ actual.roots, ex (invE x) = x)
    (checked : actual.transport invN invE = source) :
    source.transport nm ex = actual := by
  rw [← checked]
  cases actual with
  | mk ns rs p =>
    simp only [DeclRow.transport]
    rw [list_roundtrip nm invN ns namesBound,list_roundtrip ex invE rs rootsBound]

#print axioms append_id_exact
#print axioms append_new_lookup
#print axioms inverse_unique
#print axioms readback_exact
#print axioms allocated_exact
#print axioms bound_readback_row
#print axioms reach_transport
#print axioms reach_reflect
#print axioms reachable_name_reflect
#print axioms reflect_declared_names
#print axioms declaration_roundtrip_exact
end DecoderBinding

