import KernelLevels.Right
namespace KernelLevels
def allZero : Values := ⟨fun _ => 0, fun _ => 0⟩
def allOne : Values := ⟨fun _ => 1, fun _ => 1⟩

theorem normalizesToZero_atOne (l : Level) :
    normalizesToZero l = true ↔ l.eval allOne = 0 := by
  induction l with
  | zero | succ | param | mvar => simp [normalizesToZero, Level.eval, allOne]
  | max a b ha hb =>
    simp [normalizesToZero, Level.eval, ha, hb, Nat.max_eq_zero_iff]
  | imax a b ha hb =>
    simp only [normalizesToZero, Level.eval, hb]
    split <;> omega

theorem isNotZero_atZero (l : Level) :
    isNotZero l = true ↔ 0 < l.eval allZero := by
  induction l with
  | zero | succ | param | mvar => simp [isNotZero, Level.eval, allZero]
  | max a b ha hb =>
    simp only [isNotZero, Level.eval, Bool.or_eq_true, ha, hb]
    omega
  | imax a b ha hb =>
    simp only [isNotZero, Level.eval, hb]
    split <;> omega

/-- Complete specification of the theorem header predicate for all level trees. -/
theorem theoremUniverseGuard_iff (l : Level) :
    normalizesToZero l = true ↔ ∀ ρ : Values, l.eval ρ = 0 := by
  constructor
  · intro h ρ
    exact normalizesToZero_right ρ h
  · intro h
    exact (normalizesToZero_atOne l).2 (h allOne)

/-- Complete specification of the positivity shortcut, not merely its soundness. -/
theorem universePositiveGuard_iff (l : Level) :
    isNotZero l = true ↔ ∀ ρ : Values, 0 < l.eval ρ := by
  constructor
  · intro h ρ
    exact isNotZero_right ρ h
  · intro h
    exact (isNotZero_atZero l).2 (h allZero)

#print axioms normalizesToZero_atOne
#print axioms isNotZero_atZero
#print axioms theoremUniverseGuard_iff
#print axioms universePositiveGuard_iff
end KernelLevels