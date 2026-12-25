import Lean
namespace RestrictedLoader
structure Entry where
  name : Lean.Name
  statement : List UInt8
  value : Option (List UInt8)
deriving DecidableEq, Repr
abbrev Authority := Lean.Name → Option Entry
structure Cached where
  entry : Entry
  hasValue : Bool
deriving DecidableEq
abbrev Cache := Lean.Name → Option Cached
def Good (auth : Authority) (cache : Cache) : Prop :=
  ∀ n c, cache n = some c → auth n = some c.entry ∧ c.entry.name = n ∧
    (c.hasValue = true → c.entry.value.isSome = true)
def put (cache : Cache) (n : Lean.Name) (c : Cached) : Cache :=
  fun k => if k = n then some c else cache k
-- An authority read is not a fingerprint; exact structured declaration bytes
-- include complete statement and value. Candidate cannot supply this map.
def permitted (auth : Authority) (skip : Lean.Name → Bool) (n : Lean.Name)
    (observed : Entry) : Bool :=
  !skip n && observed.name == n && auth n == some observed
def load (auth : Authority) (skip : Lean.Name → Bool) (cache : Cache)
    (n : Lean.Name) (observed : Entry) : Option Cache :=
  if permitted auth skip n observed then
    some (put cache n ⟨observed,false⟩) else none
def value (auth : Authority) (skip : Lean.Name → Bool) (cache : Cache)
    (n : Lean.Name) (observed : Entry) : Option Cache := do
  let c ← cache n
  if permitted auth skip n observed && c.entry == observed && observed.value.isSome then
    some (put cache n ⟨observed,true⟩)
  else none
theorem permitted_sound {auth skip n observed}
    (h : permitted auth skip n observed = true) :
    skip n = false ∧ observed.name = n ∧ auth n = some observed := by
  simpa [permitted, Bool.and_eq_true, and_assoc] using h
theorem put_good {auth cache n c} (h : Good auth cache)
    (exactEntry : auth n = some c.entry)
    (exactName : c.entry.name = n)
    (valueValid : c.hasValue = true → c.entry.value.isSome = true) :
    Good auth (put cache n c) := by
  intro k a ha
  by_cases hk : k = n
  · subst k; simp [put] at ha; subst a
    exact ⟨exactEntry,exactName,valueValid⟩
  · exact h k a (by simpa [put,hk] using ha)
theorem load_good {auth skip cache n observed cache'}
    (before : Good auth cache)
    (h : load auth skip cache n observed = some cache') :
    Good auth cache' ∧ skip n = false ∧ cache' n = some ⟨observed,false⟩ := by
  by_cases hp : permitted auth skip n observed = true
  · simp [load,hp] at h; subst cache'
    have ⟨hs,hn,he⟩ := permitted_sound hp
    refine ⟨put_good before he hn (by simp),hs,?_⟩
    simp [put]
  · simp [load,hp] at h
theorem value_good {auth skip cache n observed cache'}
    (before : Good auth cache)
    (h : value auth skip cache n observed = some cache') :
    Good auth cache' ∧ skip n = false ∧ cache' n = some ⟨observed,true⟩ ∧
    cache n = some ⟨observed,false⟩ ∨
    Good auth cache' ∧ skip n = false ∧ cache' n = some ⟨observed,true⟩ ∧
    cache n = some ⟨observed,true⟩ := by
  cases hc : cache n with
  | none => simp [value,hc] at h
  | some c =>
    by_cases hp : permitted auth skip n observed = true ∧ c.entry = observed ∧ observed.value.isSome = true
    · have ⟨permit,eq,existsV⟩ := hp
      simp [value,hc,permit,eq,existsV] at h
      subst cache'
      have ⟨hs,hn,he⟩ := permitted_sound permit
      have hg : Good auth (put cache n ⟨observed,true⟩) :=
        put_good before he hn (fun _ => existsV)
      have new : put cache n ⟨observed,true⟩ n = some ⟨observed,true⟩ := by simp [put]
      rcases c with ⟨entry, flag⟩; simp at eq; subst entry
      cases flag
      · exact Or.inl ⟨hg,hs,new,rfl⟩
      · exact Or.inr ⟨hg,hs,new,rfl⟩
    · simp [value,hc,Bool.and_eq_true,and_assoc,hp] at h
-- Trace theorem: repeated lazy loads preserve all exact stock authority
-- entries and never produce a value for an absent or changed declaration.
inductive Action where
 | load (n : Lean.Name) (observed : Entry)
 | value (n : Lean.Name) (observed : Entry)
def apply (auth : Authority) (skip : Lean.Name → Bool) (cache : Cache) : Action → Option Cache
  | .load n x => load auth skip cache n x
  | .value n x => value auth skip cache n x
def run (auth : Authority) (skip : Lean.Name → Bool) (cache : Cache) :
    List Action → Option Cache
  | [] => some cache
  | a::as => do run auth skip (← apply auth skip cache a) as
theorem action_good {auth skip cache a cache'} (before : Good auth cache)
    (h : apply auth skip cache a = some cache') : Good auth cache' := by
  cases a with
  | load n x => exact (load_good before h).1
  | value n x => exact (value_good before h).elim (fun h => h.1) (fun h => h.1)
theorem trace_good {auth skip cache cache' actions}
    (before : Good auth cache) (h : run auth skip cache actions = some cache') :
    Good auth cache' := by
  induction actions generalizing cache with
  | nil => simp [run] at h; subst cache'; exact before
  | cons a as ih =>
    cases ha : apply auth skip cache a with
    | none => simp [run,ha] at h
    | some c =>
      simp [run,ha] at h
      exact ih (action_good before ha) h
theorem absent_rejects {auth skip cache n observed} (h : auth n = none) :
    load auth skip cache n observed = none := by simp [load,permitted,h]
theorem changed_rejects {auth skip cache n observed expected}
    (h : auth n = some expected) (diff : observed ≠ expected) :
    load auth skip cache n observed = none := by
  have hne : expected ≠ observed := Ne.symm diff
  simp [load,permitted,h,hne]
end RestrictedLoader
#print axioms RestrictedLoader.permitted_sound
#print axioms RestrictedLoader.load_good
#print axioms RestrictedLoader.value_good
#print axioms RestrictedLoader.trace_good
#print axioms RestrictedLoader.absent_rejects
#print axioms RestrictedLoader.changed_rejects


