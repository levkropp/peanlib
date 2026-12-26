import Substitution
namespace RustConst
open RustScope KernelLevels RustLevelFlags SleanMetadata
set_option maxHeartbeats 8000000

def subExpected (db : Db) (k : Key) : Option Substitution := do
  let ps ← TableLookup db.lists k.1
  let names ← paramNames ps.trees
  let values ← TableLookup db.lists k.2
  makeSub names values.trees

theorem sub_expected_valid (db : Db) (k : Key) (s : Substitution) (h : subExpected db k=some s) :
    s.Valid := by
  change ((TableLookup db.lists k.1).bind fun ps => (paramNames ps.trees).bind fun names =>
    (TableLookup db.lists k.2).bind fun values=>makeSub names values.trees)=some s at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨ps,_,names,_,values,_,hs⟩ := h
  exact (make_sub_exact names values.trees s hs).2.2

def idSub : Substitution := ⟨[],[]⟩

theorem empty_sub_identity (s : Substitution) (v : s.Valid) (h : s.ps.isEmpty=true) : s=idSub := by
  cases s with
  | mk ps values =>
    have hp : ps=[] := by simpa using h
    subst ps
    have hv : values=[] := by simpa [Substitution.Valid] using v.symm
    subst values
    rfl

structure SubState where
  rows : List Substitution
  index : Key→Option Nat

def SubState.Valid (db : Db) (s : SubState) : Prop :=
  s.rows[0]?=some idSub ∧
  (∀ sub∈s.rows,sub.Valid) ∧
  (∀ k i, s.index k=some i → ∃ sub,subExpected db k=some sub ∧ s.rows[i]?=some sub)

def SubState.empty : SubState := ⟨[idSub],fun _=>none⟩

theorem empty_substate (db : Db) : SubState.empty.Valid db := by
  refine ⟨rfl,?_,?_⟩
  · intro sub h
    simp [SubState.empty] at h
    subst sub
    rfl
  · intro k i h
    cases h

/-- A new native substitution ID is exactly the prior vector length. The
mathematical index maps the full pair of checked level-list IDs. It has
no assumed hash injectivity, and the readback is by exact key equality. -/
def appendSub (s : SubState) (k : Key) (sub : Substitution) : SubState :=
  ⟨s.rows++[sub],fun j=> if j=k then some s.rows.length else s.index j⟩

theorem append_old (s : SubState) (k : Key) (sub old : Substitution) (i : Nat)
    (h : s.rows[i]?=some old) : (appendSub s k sub).rows[i]?=some old := by
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  rw [appendSub,List.getElem?_append_left hi]
  exact h

theorem append_new (s : SubState) (k : Key) (sub : Substitution) :
    (appendSub s k sub).rows[s.rows.length]?=some sub := by
  rw [appendSub,List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem append_valid (db : Db) (s : SubState) (k : Key) (sub : Substitution)
    (v : s.Valid db) (h : subExpected db k=some sub) :
    (appendSub s k sub).Valid db := by
  refine ⟨append_old _ _ _ _ _ v.1,?_,?_⟩
  · intro r hr
    simp [appendSub] at hr
    rcases hr with hr|rfl
    · exact v.2.1 _ hr
    · exact sub_expected_valid _ _ _ h
  · intro j i hi
    simp only [appendSub] at hi
    split at hi
    · rename_i he
      cases hi
      subst j
      exact ⟨sub,h,append_new _ _ _⟩
    · obtain ⟨old,ho,hr⟩ := v.2.2 _ _ hi
      exact ⟨old,ho,append_old _ _ _ _ _ hr⟩

def indexedMake (db : Db) (s : SubState) (k : Key) : Option (SubState×Nat) := do
  let sub ← subExpected db k
  if sub.ps.isEmpty then some (s,0)
  else match s.index k with
    | some i => some (s,i)
    | none => some (appendSub s k sub,s.rows.length)

theorem indexed_make_sound (db : Db) (s t : SubState) (k : Key) (i : Nat)
    (v : s.Valid db) (h : indexedMake db s k=some (t,i)) :
    t.Valid db ∧ ∃ sub,subExpected db k=some sub ∧ t.rows[i]?=some sub := by
  change ((subExpected db k).bind fun sub =>
    if sub.ps.isEmpty then some (s,0) else match s.index k with
    | some i=>some (s,i) | none=>some (appendSub s k sub,s.rows.length))=some (t,i) at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨sub,hsub,hh⟩ := h
  split at hh
  · rename_i empty
    cases hh
    have he := empty_sub_identity sub (sub_expected_valid _ _ _ hsub) empty
    exact ⟨v,sub,hsub,by rw [he];exact v.1⟩
  · split at hh
    · rename_i i' hi
      cases hh
      obtain ⟨r,hr,hrow⟩ := v.2.2 k _ hi
      exact ⟨v,r,hr,hrow⟩
    · cases hh
      exact ⟨append_valid _ _ _ _ v hsub,sub,hsub,append_new _ _ _⟩

inductive SubReach (db : Db) : SubState→Prop where
  | empty : SubReach db SubState.empty
  | next {s t : SubState} {i : Nat} (h : SubReach db s) (k : Key) (hs : indexedMake db s k=some (t,i)) : SubReach db t

theorem sub_reach_valid (db : Db) {s : SubState} (h : SubReach db s) : s.Valid db := by
  induction h
  case empty => exact empty_substate db
  case next h k hs ih => exact (indexed_make_sound _ _ _ _ _ ih hs).1

theorem reachable_sub_id_sound (db : Db) (s t : SubState) (k : Key) (i : Nat)
    (reach : SubReach db s) (h : indexedMake db s k=some (t,i)) :
    ∃ sub,subExpected db k=some sub ∧ t.rows[i]?=some sub ∧
      (∀ l ρ,(rawSub sub l).eval ρ=l.eval (ρ.withParams sub.ps sub.values)) ∧ SubReach db t := by
  obtain ⟨_,sub,he,hr⟩ := indexed_make_sound _ _ _ _ _ (sub_reach_valid _ reach) h
  exact ⟨sub,he,hr,raw_sub_sound _,.next reach k h⟩

#print axioms sub_expected_valid
#print axioms empty_sub_identity
#print axioms empty_substate
#print axioms append_old
#print axioms append_new
#print axioms append_valid
#print axioms indexed_make_sound
#print axioms sub_reach_valid
#print axioms reachable_sub_id_sound
end RustConst
