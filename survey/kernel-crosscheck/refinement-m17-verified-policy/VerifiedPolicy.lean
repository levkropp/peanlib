import ActualGate
import Std.Tactic.BVDecide
open DirectRegistration
namespace VerifiedPolicy
def loadChoice (name target : Nat) (stock : Bool) (probe : Option Nat) : Nat :=
  if name = target then 2 else
  if stock then 1 else
  if probe = some name ∧ name ≥ 2147483648 then 3 else 0
theorem choice_target {name target stock probe} :
    loadChoice name target stock probe = 2 ↔ name = target := by
  by_cases h : name = target
  · simp [loadChoice,h]
  · cases stock <;> by_cases p : probe = some name ∧ name ≥ 2147483648 <;> simp [loadChoice,h,p]
theorem choice_stock {name target stock probe} :
    loadChoice name target stock probe = 1 ↔ name ≠ target ∧ stock = true := by
  by_cases h : name = target
  · simp [loadChoice,h]
  · cases stock <;> by_cases p : probe = some name ∧ name ≥ 2147483648 <;> simp [loadChoice,h,p]
theorem choice_optional {name target stock probe} :
    loadChoice name target stock probe = 3 ↔
      name ≠ target ∧ stock = false ∧ probe = some name ∧ name ≥ 2147483648 := by
  by_cases h : name = target
  · simp [loadChoice,h]
  · cases stock <;> by_cases p : probe = some name ∧ name ≥ 2147483648 <;> simp [loadChoice,h,p]
theorem choice_denied {name target stock probe} :
    loadChoice name target stock probe = 0 ↔
      name ≠ target ∧ stock = false ∧ ¬(probe = some name ∧ name ≥ 2147483648) := by
  by_cases h : name = target
  · simp [loadChoice,h]
  · cases stock <;> by_cases p : probe = some name ∧ name ≥ 2147483648 <;> simp [loadChoice,h,p]
def applyLoadChoice (a : Authority) (s : Runtime) (n : Nat) : Runtime :=
  match loadChoice n a.target (a.stock.contains n) s.probe with
  | 2 => s
  | 1 => {s with loaded := n::s.loaded}
  | 3 => {s with optionalAbsent := n::s.optionalAbsent}
  | _ => {s with denied := true}
theorem load_choice_refines (a : Authority) (s : Runtime) (n : Nat)
    (generated : a.generated n = decide (n ≥ 2147483648)) :
    applyLoadChoice a s n = step a s (.load n) := by
  by_cases h : n = a.target
  · simp [applyLoadChoice,loadChoice,step,h]
  · by_cases m : n ∈ a.stock
    · simp [applyLoadChoice,loadChoice,step,h,m]
    · by_cases p : s.probe = some n ∧ n ≥ 2147483648
      · simp [applyLoadChoice,loadChoice,step,h,m,p,generated]
      · simp [applyLoadChoice,loadChoice,step,h,m,p,generated]
def valueChoice (loaded hasValue : Bool) : Bool := loaded && hasValue
def registrationChoice (workerOk denied native targetFresh : Bool) : Bool :=
  workerOk && !denied && !native && targetFresh
theorem value_choice_refines (a : Authority) (s : Runtime) (n : Nat) :
    (if valueChoice (s.loaded.contains n) (a.hasValue n)
      then {s with values := n::s.values} else {s with denied:=true}) =
    step a s (.value n) := by simp [valueChoice,step,Bool.and_eq_true]
theorem final_choice_refines (a : Authority) (s : Runtime) (ok : Bool) :
    (if registrationChoice ok s.denied s.native (!a.stock.contains a.target)
      then some (a.target::a.stock) else none) = register a s ok := rfl
-- BitVec source arithmetic corresponds to u32::wrapping_mul and unsigned shift.
def declCacheSlot (n : BitVec 32) : BitVec 32 :=
    (n * 0x9e3779b9#32) >>> 20
theorem decl_cache_slot_bound (n : BitVec 32) : declCacheSlot n < 4096#32 := by
  unfold declCacheSlot
  change (BitVec.ushiftRight (n * 0x9e3779b9#32) 20).toNat < 4096
  exact BitVec.toNat_ushiftRight_lt _ _ (by decide)
def declCacheHit (request cached : Nat) (present : Bool) : Bool :=
  decide (request = cached) && present
theorem cache_collision_guard (request cached : Nat) (present : Bool) :
    declCacheHit request cached present = true ↔ request = cached ∧ present = true := by
  simp [declCacheHit,Bool.and_eq_true]
def arenaChoice (used cap max : Nat) : Nat × Nat :=
  if used < cap then (1,used) else
  if used = cap ∧ cap > 0 ∧ cap ≤ max/2 then (2,cap*2) else (0,0)
theorem arena_slot_sound (used cap max : Nat) :
   (arenaChoice used cap max).1 = 1 →
   (arenaChoice used cap max).2 = used ∧ used < cap ∧ used+1 ≤ cap := by
  by_cases h : used < cap
  · simp [arenaChoice,h]; omega
  · by_cases h₂ : used = cap ∧ cap > 0 ∧ cap ≤ max/2 <;> simp [arenaChoice,h,h₂]
theorem arena_grow_sound (used cap max : Nat) :
   (arenaChoice used cap max).1 = 2 →
   used = cap ∧ (arenaChoice used cap max).2 = cap*2 ∧ cap < cap*2 ∧ cap*2 ≤ max := by
  by_cases h : used < cap
  · simp [arenaChoice,h]
  · by_cases h₂ : used = cap ∧ cap > 0 ∧ cap ≤ max/2
    · simp [arenaChoice,h,h₂]; omega
    · simp [arenaChoice,h,h₂]
end VerifiedPolicy
#print axioms VerifiedPolicy.choice_target
#print axioms VerifiedPolicy.choice_stock
#print axioms VerifiedPolicy.choice_optional
#print axioms VerifiedPolicy.choice_denied
#print axioms VerifiedPolicy.load_choice_refines
#print axioms VerifiedPolicy.value_choice_refines
#print axioms VerifiedPolicy.final_choice_refines
#print axioms VerifiedPolicy.decl_cache_slot_bound
#print axioms VerifiedPolicy.cache_collision_guard
#print axioms VerifiedPolicy.arena_slot_sound
#print axioms VerifiedPolicy.arena_grow_sound


