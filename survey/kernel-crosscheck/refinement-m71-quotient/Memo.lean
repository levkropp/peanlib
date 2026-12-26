import Tags
namespace RustCheck
open RustConst RustScope KernelLevels RustLevelFlags SleanMetadata
set_option maxHeartbeats 8000000

/-- Actual counters are u64 and are compared to saved marks. A successful
check must have fewer than a full modulus of increments between marks for
zero difference to imply zero events. This is an explicit source-runtime
obligation, not silently assuming unbounded mathematical integers. -/
def afterEvents (mark : UInt64) (n : Nat) : UInt64 := mark+UInt64.ofNat n

theorem counter_events_zero (mark : UInt64) (n : Nat) (bound : n<2^64) :
    afterEvents mark n=mark ↔ n=0 := by
  constructor
  · intro h
    have hh := congrArg UInt64.toNat h
    simp only [afterEvents,UInt64.toNat_add,UInt64.toNat_ofNat'] at hh
    rw [Nat.mod_eq_of_lt bound] at hh
    have hm := mark.toNat_lt
    omega
  · rintro rfl
    exact UInt64.toNat.inj (by simp [afterEvents])

theorem wrapped_zero_example (mark : UInt64) : afterEvents mark (2^64)=mark := by
  apply UInt64.toNat.inj
  simp [afterEvents]

theorem params_empty_no_flag (l : Level) (h : params l=[]) : hasParam l=false := by
  induction l <;> simp_all [params,hasParam]

/-- The actual scope-counter increment cannot be triggered by a successful
declaration-mode check whose exact published uparams list has no names. -/
theorem scoped_empty_impossible (db : Db) (psId i : Nat) (ls : LevelListRow) (row : LevelRow)
    (hl : TableLookup db.lists psId=some ls) (hp : paramNames ls.trees=some [])
    (hr : TableLookup db.levels i=some row) (h : Scoped db (psId,i)) :
    hasParam row.tree=false := by
  have hall := scoped_readback db psId i [] ls row hl hp hr h
  have he : params row.tree=[] := by
    cases eq : params row.tree with
    | nil => rfl
    | cons n rest =>
      have he := hall n (by rw [eq];simp)
      cases he
  exact params_empty_no_flag _ he

structure Entry (Ty : Type) where
  tag : Tag
  checkedTy : Ty

abbrev TypeCache (Ty : Type) := Nat→Option (Entry Ty)

def emptyCache (Ty : Type) : TypeCache Ty := fun _=>none
def priorTag {Ty : Type} (c : TypeCache Ty) (k : Nat) : Tag :=
  match c k with | none=>unchecked | some e=>e.tag

def update {Ty : Type} (c : TypeCache Ty) (k : Nat) (e : Entry Ty) : TypeCache Ty :=
  fun j=>if j=k then some e else c j

/-- Model actual checked_before: exact key and a permitted tag are both
required. The returned Boolean is the real scopedUsed-counter effect. -/
def hit {Ty : Type} (c : TypeCache Ty) (k : Nat) (q : Request) : Option (Ty×Bool) := do
  let e ← c k
  let b ← answers e.tag q.query q.paramsId
  pure (e.checkedTy,b)

def keep {Ty : Type} (c : TypeCache Ty) (k : Nat) (t : Ty) (q : Request) (scopedUsed modeUsed : Bool) : TypeCache Ty :=
  if modeUsed then c else
  let tag := tagFor q scopedUsed
  if replaces tag (priorTag c k) then update c k ⟨tag,t⟩ else c

/-- Precisely the arithmetic guard and scopedUsed tag computed by the matched
keep_check and checked_tag source. -/
def keepObserved {Ty : Type} (c : TypeCache Ty) (k : Nat) (t : Ty) (q : Request)
    (scopeMark modeMark : UInt64) (scopeEvents modeEvents : Nat) : TypeCache Ty :=
  keep c k t q
    (decide (afterEvents scopeMark scopeEvents≠scopeMark))
    (decide (afterEvents modeMark modeEvents≠modeMark))

theorem observed_keep_exact {Ty : Type} (c : TypeCache Ty) (k : Nat) (t : Ty) (q : Request)
    (scopeMark modeMark : UInt64) (scopeEvents modeEvents : Nat)
    (hs : scopeEvents<2^64) (hm : modeEvents<2^64) :
    keepObserved c k t q scopeMark modeMark scopeEvents modeEvents=
      keep c k t q (decide (scopeEvents≠0)) (decide (modeEvents≠0)) := by
  have hs' : decide (afterEvents scopeMark scopeEvents≠scopeMark)=decide (scopeEvents≠0) := by
    by_cases h : scopeEvents=0
    · simp [h,afterEvents]
    · have hh : afterEvents scopeMark scopeEvents≠scopeMark := fun e=>h ((counter_events_zero _ _ hs).mp e)
      simp [h,hh]
  have hm' : decide (afterEvents modeMark modeEvents≠modeMark)=decide (modeEvents≠0) := by
    by_cases h : modeEvents=0
    · simp [h,afterEvents]
    · have hh : afterEvents modeMark modeEvents≠modeMark := fun e=>h ((counter_events_zero _ _ hm).mp e)
      simp [h,hh]
  unfold keepObserved
  rw [hs',hm']

/-- Checker judgment is generic here: a fresh check must supply a genuine
portable typed derivation. This does not assume validity of existing memo
contents and does not claim the actual check_node produces every such witness. -/
def CacheValid {Ty : Type} (J : Request→Nat→Ty→Prop) (c : TypeCache Ty) : Prop :=
  ∀ k q t b,hit c k q=some (t,b)→J q k t

def Fresh {Ty : Type} (J : Request→Nat→Ty→Prop) (k : Nat) (t : Ty) (q : Request)
    (scopedUsed modeUsed : Bool) : Prop :=
  ∀ later, Portable q later scopedUsed modeUsed→J later k t

theorem empty_cache_valid {Ty : Type} (J : Request→Nat→Ty→Prop) : CacheValid J (emptyCache Ty) := by
  intro k q t b h
  cases h

theorem keep_preserves {Ty : Type} (J : Request→Nat→Ty→Prop) (c : TypeCache Ty)
    (k : Nat) (t : Ty) (q : Request) (scopedUsed modeUsed : Bool)
    (v : CacheValid J c) (f : Fresh J k t q scopedUsed modeUsed)
    (emptyGuard : scopedUsed=true→q.query=false→q.paramsId≠emptyTag) :
    CacheValid J (keep c k t q scopedUsed modeUsed) := by
  intro j later out b h
  by_cases modeH : modeUsed=true
  · simp only [keep,modeH,if_true] at h
    exact v _ _ _ _ h
  · have modeF : modeUsed=false := Bool.eq_false_iff.mpr modeH
    subst modeUsed
    by_cases replace : replaces (tagFor q scopedUsed) (priorTag c k)=true
    · have hkeep : keep c k t q scopedUsed false = update c k ⟨tagFor q scopedUsed,t⟩ := by
        simp [keep,replace]
      rw [hkeep] at h
      by_cases eq : j=k
      · subst j
        unfold hit at h
        have he : update c k ⟨tagFor q scopedUsed,t⟩ k=some ⟨tagFor q scopedUsed,t⟩ := by simp [update]
        rw [he] at h
        change ((answers (tagFor q scopedUsed) later.query later.paramsId).bind fun bb=>some (t,bb))=some (out,b) at h
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨bb,ha,hh⟩ := h
        cases hh
        exact f later (hit_portable q later scopedUsed _ emptyGuard ha)
      · have hu : (update c k ⟨tagFor q scopedUsed,t⟩) j=c j := by simp [update,eq]
        unfold hit at h
        rw [hu] at h
        exact v _ _ _ _ h
    · have hkeep : keep c k t q scopedUsed false = c := by simp [keep,replace]
      rw [hkeep] at h
      exact v _ _ _ _ h

inductive Reach {Ty : Type} (J : Request→Nat→Ty→Prop) : TypeCache Ty→Prop where
  | empty : Reach J (emptyCache Ty)
  | step {c : TypeCache Ty} (old : Reach J c) (k : Nat) (t : Ty) (q : Request) (scopedUsed modeUsed : Bool)
      (f : Fresh J k t q scopedUsed modeUsed)
      (hg : scopedUsed=true→q.query=false→q.paramsId≠emptyTag) :
      Reach J (keep c k t q scopedUsed modeUsed)
  | clear {c : TypeCache Ty} (old : Reach J c) : Reach J (emptyCache Ty)

theorem reachable_cache {Ty : Type} (J : Request→Nat→Ty→Prop) {c : TypeCache Ty} (r : Reach J c) :
    CacheValid J c := by
  induction r
  case empty => exact empty_cache_valid J
  case step old k t q scopedUsed modeUsed f hg ih =>
    exact keep_preserves _ _ _ _ _ _ _ ih f hg
  case clear old ih => exact empty_cache_valid J

theorem reachable_hit {Ty : Type} (J : Request→Nat→Ty→Prop) (c : TypeCache Ty) (k : Nat) (q : Request)
    (t : Ty) (b : Bool) (r : Reach J c) (h : hit c k q=some (t,b)) : J q k t :=
  reachable_cache J r k q t b h

#print axioms counter_events_zero
#print axioms wrapped_zero_example
#print axioms params_empty_no_flag
#print axioms scoped_empty_impossible
#print axioms observed_keep_exact
#print axioms empty_cache_valid
#print axioms keep_preserves
#print axioms reachable_cache
#print axioms reachable_hit
end RustCheck
