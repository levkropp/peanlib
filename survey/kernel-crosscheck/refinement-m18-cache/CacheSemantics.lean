import Lean
namespace NbeMemo
structure EvalKey where
  expr : Nat
  env : Nat
  sub : Nat
deriving DecidableEq, Repr
structure InstKey where
  closure : Nat
  argument : Nat
deriving DecidableEq, Repr
abbrev Table (K V : Type) := Nat → Option (K × V)
def sound (denotes : K → V → Prop) (table : Table K V) : Prop :=
  ∀ i k v, table i = some (k,v) → denotes k v
def hit [DecidableEq K] (table : Table K V) (slot : Nat) (key : K) : Option V := do
  let (old,v) ← table slot
  if old=key then some v else none
def insert (table : Table K V) (slot : Nat) (key : K) (value : V) : Table K V :=
  fun i => if i=slot then some (key,value) else table i
theorem hit_sound [DecidableEq K] {denotes : K→V→Prop} {table : Table K V}
    (h : sound denotes table) {slot key v}
    (r : hit table slot key = some v) : denotes key v := by
  cases he : table slot with
  | none => simp [hit,he] at r
  | some q =>
    rcases q with ⟨k,w⟩
    by_cases hk : k=key
    · simp [hit,he,hk] at r; subst k;subst w
      exact h slot key v he
    · simp [hit,he,hk] at r
theorem write_sound {denotes : K→V→Prop} {table : Table K V}
    (h : sound denotes table) (slot : Nat) (key : K) (value : V)
    (hv : denotes key value) : sound denotes (insert table slot key value) := by
  intro i k v r
  by_cases hi : i=slot
  · subst i; simp [insert] at r; obtain ⟨r1,r2⟩ := r;subst k;subst v;exact hv
  · exact h i k v (by simpa [insert,hi] using r)
theorem collided_key_misses [DecidableEq K] {table : Table K V} {slot : Nat} {old key : K} {v : V}
    (h : table slot = some (old,v)) (diff : old ≠ key) : hit table slot key = none := by
  simp [hit,h,diff]
/-- Closed evaluation cache drops env only after exact semantic fact. -/
def closeEnv (closed : Bool) (k : EvalKey) : EvalKey :=
  if closed then {k with env:=0} else k
theorem closed_key_hit_sound {denotes : EvalKey→V→Prop} {table : Table EvalKey V}
    (sound₀ : sound denotes table) {q : EvalKey} {closed : Bool} {slot : Nat} {v : V}
    (independent : ∀ x, denotes (closeEnv closed q) x → denotes q x)
    (hit₀ : hit table slot (closeEnv closed q) = some v) : denotes q v :=
  independent v (hit_sound sound₀ hit₀)
/-- Symmetric exact-value-ID keys; no canonical closure equality alias. -/
def pair (a b : Nat) : Nat × Nat := if a≤b then (a,b) else (b,a)
theorem pair_cases (a b : Nat) : pair a b = (a,b) ∨ pair a b = (b,a) := by
  by_cases h : a≤b <;> simp [pair,h]
theorem pair_symm (a b : Nat) : pair a b = pair b a := by
  by_cases h : a≤b <;> by_cases h' : b≤a <;> simp [pair,h,h'] <;> omega
def memoGood (conv : Nat→Nat→Prop) (memo : List (Nat×Nat)) : Prop :=
  ∀ a b, (a,b)∈memo → conv a b
theorem memo_success_insert {conv : Nat→Nat→Prop} (sym : ∀ a b, conv a b→conv b a)
    {memo} (h : memoGood conv memo) {a b} (heq : conv a b) :
    memoGood conv (pair a b :: memo) := by
  intro x y hy
  simp only [List.mem_cons] at hy
  rcases hy with hp | hp
  · rcases pair_cases a b with h' | h'
    · rw [h'] at hp; cases hp; exact heq
    · rw [h'] at hp; cases hp; exact sym a b heq
  · exact h x y hp
theorem memo_hit_sound {conv : Nat→Nat→Prop} (sym : ∀ a b, conv a b→conv b a)
    {memo} (h : memoGood conv memo) {a b} (hit : pair a b ∈ memo) :
    conv a b := by
  rcases pair_cases a b with h' | h'
  · exact h a b (by simpa [h'] using hit)
  · exact sym b a (h b a (by simpa [h'] using hit))
/-- Dirty marks exactly abstract the source dirty list (duplicates allowed)
    and full-table fallback. -/
structure Dirty where
  slots : List Nat := []
  full : Bool := false
def mark (d : Dirty) (slot len : Nat) : Dirty :=
  if d.full then d else
  if d.slots.length < len/4 then {d with slots:=slot::d.slots}
  else {d with full:=true}
def covered (d : Dirty) (t : Table K V) : Prop :=
  ∀ i k v, t i=some (k,v) → d.full=true ∨ i∈d.slots
theorem mark_covers_write {d : Dirty} {table : Table K V} (h : covered d table)
    (slot len : Nat) (key : K) (value : V) :
    covered (mark d slot len) (insert table slot key value) := by
  intro i k v r
  by_cases full : d.full=true
  · simp [mark,full]
  · by_cases sparse : d.slots.length < len/4
    · by_cases eq : i=slot
      · simp [mark,full,sparse,eq]
      · have old : table i=some (k,v) := by simpa [insert,eq] using r
        rcases h i k v old with ho | ho
        · contradiction
        · simp [mark,full,sparse,ho]
    · simp [mark,full,sparse]
def reset (d : Dirty) (t : Table K V) : Table K V :=
  fun i => if d.full=true ∨ i∈d.slots then none else t i
/-- Even if value IDs are recycled, no prior entry survives a covered reset.
    This is stronger than comparing old/new conversion relations. -/
theorem reset_all {d : Dirty} {t : Table K V} (h : covered d t) :
    ∀ i, reset d t i = none := by
  intro i
  cases e : t i with
  | none => simp [reset,e]
  | some p => rcases p with ⟨k,v⟩;simp [reset,h i k v e]
theorem next_epoch_sound {d : Dirty} {t : Table K V} (h : covered d t) (newRel : K→V→Prop) :
    sound newRel (reset d t) := by
  intro i k v hi
  rw [reset_all h i] at hi
  contradiction
end NbeMemo
#print axioms NbeMemo.hit_sound
#print axioms NbeMemo.write_sound
#print axioms NbeMemo.collided_key_misses
#print axioms NbeMemo.closed_key_hit_sound
#print axioms NbeMemo.pair_symm
#print axioms NbeMemo.memo_success_insert
#print axioms NbeMemo.memo_hit_sound
#print axioms NbeMemo.mark_covers_write
#print axioms NbeMemo.reset_all
#print axioms NbeMemo.next_epoch_sound


