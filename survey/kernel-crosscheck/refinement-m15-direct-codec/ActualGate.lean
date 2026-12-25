import Lean
namespace DirectRegistration
abbrev Key := Nat
structure Runtime where
  loaded : List Key := []
  values : List Key := []
  optionalAbsent : List Key := []
  probe : Option Key := none
  denied : Bool := false
  native : Bool := false
deriving DecidableEq
structure Authority where
  stock : List Key
  target : Key
  generated : Key → Bool
  hasValue : Key → Bool
def Good (a : Authority) (s : Runtime) : Prop :=
  (∀ n, n ∈ s.loaded → n ∈ a.stock) ∧
  (∀ n, n ∈ s.values → n ∈ s.loaded ∧ a.hasValue n = true) ∧
  (∀ n, n ∈ s.optionalAbsent → n ∉ a.stock ∧ a.generated n = true)
inductive Event where
 | probe (n : Option Key)
 | load (n : Key)
 | value (n : Key)
 | semanticMissing (n : Key)
 | native
def step (a : Authority) (s : Runtime) : Event → Runtime
 | .probe n => {s with probe := n}
 | .load n =>
    if n = a.target then s
    else if n ∈ a.stock then {s with loaded := n :: s.loaded}
    else if s.probe = some n ∧ a.generated n = true then
      {s with optionalAbsent := n :: s.optionalAbsent}
    else {s with denied := true}
 | .value n =>
    if n ∈ s.loaded ∧ a.hasValue n = true then {s with values := n :: s.values}
    else {s with denied := true}
 | .semanticMissing n => if n = a.target then s else {s with denied := true}
 | .native => {s with native := true}
theorem step_good {a s} (h : Good a s) (e : Event) : Good a (step a s e) := by
  obtain ⟨hl,hv,ho⟩ := h
  cases e with
  | probe => simpa [step,Good] using And.intro hl (And.intro hv ho)
  | native => simpa [step,Good] using And.intro hl (And.intro hv ho)
  | semanticMissing n =>
    by_cases hn : n = a.target <;> simpa [step,hn,Good] using And.intro hl (And.intro hv ho)
  | load n =>
    by_cases ht : n = a.target
    · simpa [step,ht,Good] using And.intro hl (And.intro hv ho)
    · by_cases hs : n ∈ a.stock
      · simp only [step,ht,hs,if_false,if_true]
        constructor
        · intro k hk
          simp at hk
          rcases hk with he | he
          · subst k; exact hs
          · exact hl k he
        · constructor
          · intro k hk
            have ⟨hm,hv'⟩ := hv k hk
            exact ⟨by simp [hm],hv'⟩
          · exact ho
      · by_cases hp : s.probe = some n ∧ a.generated n = true
        · simp only [step,ht,hs,hp,if_false]
          refine ⟨hl,hv,?_⟩
          intro k hk
          simp at hk
          rcases hk with he | he
          · subst k; exact ⟨hs,hp.2⟩
          · exact ho k he
        · simpa [step,ht,hs,hp,Good] using And.intro hl (And.intro hv ho)
  | value n =>
    by_cases hp : n ∈ s.loaded ∧ a.hasValue n = true
    · simp only [step,hp]
      refine ⟨hl,?_,ho⟩
      intro k hk
      simp at hk
      rcases hk with he | he
      · subst k; exact hp
      · exact hv k he
    · simpa [step,hp,Good] using And.intro hl (And.intro hv ho)
theorem denied_monotone (a : Authority) (s : Runtime) (e : Event)
    (h : s.denied = true) : (step a s e).denied = true := by
  cases e with
  | probe => exact h
  | native => simp [step,h]
  | semanticMissing n => by_cases ht : n = a.target <;> simp [step,ht,h]
  | load n =>
    by_cases ht : n = a.target <;> by_cases hs : n ∈ a.stock <;>
      by_cases hp : s.probe = some n ∧ a.generated n = true <;> simp [step,ht,hs,hp,h]
  | value n => by_cases hp : n ∈ s.loaded ∧ a.hasValue n = true <;> simp [step,hp,h]
theorem native_monotone (a : Authority) (s : Runtime) (e : Event)
    (h : s.native = true) : (step a s e).native = true := by
  cases e with
  | probe => exact h
  | native => simp [step,h]
  | semanticMissing n => by_cases ht : n = a.target <;> simp [step,ht,h]
  | load n =>
    by_cases ht : n = a.target <;> by_cases hs : n ∈ a.stock <;>
      by_cases hp : s.probe = some n ∧ a.generated n = true <;> simp [step,ht,hs,hp,h]
  | value n => by_cases hp : n ∈ s.loaded ∧ a.hasValue n = true <;> simp [step,hp,h]

def trace (a : Authority) (s : Runtime) : List Event → Runtime
 | [] => s
 | e::es => trace a (step a s e) es
theorem trace_good {a s} (h : Good a s) (events : List Event) :
    Good a (trace a s events) := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (step_good h e)
theorem trace_denied {a s} (h : s.denied = true) (events : List Event) :
    (trace a s events).denied = true := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (denied_monotone a s e h)
theorem trace_native {a s} (h : s.native = true) (events : List Event) :
    (trace a s events).native = true := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (native_monotone a s e h)
-- Kernel correctness is deliberately a separate premise. This model proves
-- only the boundary actually enforced by the extra Rust registration gate.
def register (a : Authority) (s : Runtime) (workerOk : Bool) : Option (List Key) :=
  if workerOk && !s.denied && !s.native && !(a.stock.contains a.target)
    then some (a.target :: a.stock) else none
theorem registration_boundary {a s ok entries} (h : register a s ok = some entries) :
    ok = true ∧ s.denied = false ∧ s.native = false ∧ a.target ∉ a.stock ∧
    entries = a.target :: a.stock := by
  unfold register at h
  split at h
  next valid =>
    have valid' : ok = true ∧ s.denied = false ∧ s.native = false ∧ a.target ∉ a.stock := by
      simpa [Bool.and_eq_true,and_assoc] using valid
    simp at h
    exact ⟨valid'.1,valid'.2.1,valid'.2.2.1,valid'.2.2.2,h.symm⟩
  next => contradiction
theorem register_trace {a events ok entries}
    (h : register a (trace a {} events) ok = some entries) :
    Good a (trace a {} events) ∧ ok = true ∧ a.target ∉ a.stock ∧
    entries = a.target :: a.stock := by
  have v := registration_boundary h
  refine ⟨trace_good ?_ events,v.1,v.2.2.2.1,v.2.2.2.2⟩
  simp [Good]
theorem denied_never_registers {a s events ok} (h : s.denied = true) :
    register a (trace a s events) ok = none := by
  simp [register,trace_denied h events]
theorem native_never_registers {a s events ok} (h : s.native = true) :
    register a (trace a s events) ok = none := by
  simp [register,trace_native h events]
end DirectRegistration
#print axioms DirectRegistration.step_good
#print axioms DirectRegistration.trace_good
#print axioms DirectRegistration.registration_boundary
#print axioms DirectRegistration.register_trace
#print axioms DirectRegistration.denied_never_registers
#print axioms DirectRegistration.native_never_registers


