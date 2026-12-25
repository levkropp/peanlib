import Guard
namespace KernelLevels
namespace SourceGuard
inductive View where
  | zero | succ (a : Nat) | max (a b : Nat) | imax (a b : Nat) | param (n : Nat) | mvar (n : Nat)
abbrev Store := Nat → View
/-- Representation of an interned source-level identifier by its finite Lean tree. -/
inductive Represents (s : Store) : Nat → Level → Prop
  | zero : s i = .zero → Represents s i .zero
  | succ : s i = .succ a → Represents s a l → Represents s i (.succ l)
  | max : s i = .max a b → Represents s a x → Represents s b y → Represents s i (.max x y)
  | imax : s i = .imax a b → Represents s a x → Represents s b y → Represents s i (.imax x y)
  | param : s i = .param n → Represents s i (.param n)
  | mvar : s i = .mvar n → Represents s i (.mvar n)

/-- Successful finite execution of the Rust function `normalizes_to_zero`
    (including the short-circuit behavior of Rust's &&). -/
inductive ReturnsZero (s : Store) : Nat → Bool → Prop
  | zero : s i = .zero → ReturnsZero s i true
  | succ : s i = .succ a → ReturnsZero s i false
  | param : s i = .param n → ReturnsZero s i false
  | mvar : s i = .mvar n → ReturnsZero s i false
  | maxFalse : s i = .max a b → ReturnsZero s a false → ReturnsZero s i false
  | maxTrue : s i = .max a b → ReturnsZero s a true → ReturnsZero s b r → ReturnsZero s i r
  | imax : s i = .imax a b → ReturnsZero s b r → ReturnsZero s i r

theorem returnsZero_exact (h : Represents s i l) (r : ReturnsZero s i v) :
    v = normalizesToZero l := by
  induction h generalizing v with
  | zero h => cases v <;> cases r <;> simp_all [normalizesToZero] 
  | succ h _ _ => cases v <;> cases r <;> simp_all [normalizesToZero]
  | param h => cases v <;> cases r <;> simp_all [normalizesToZero]
  | mvar h => cases v <;> cases r <;> simp_all [normalizesToZero]
  | max h ha hb iha ihb =>
    cases v <;> cases r <;> simp_all [normalizesToZero]
  | imax h ha hb iha ihb =>
    cases v <;> cases r <;> simp_all [normalizesToZero]

theorem source_guard_sound (h : Represents s i l) (r : ReturnsZero s i true) :
    ∀ ρ : Values, l.eval ρ = 0 := by
  apply (theoremUniverseGuard_iff l).1
  exact (returnsZero_exact h r).symm

/-- Every represented finite tree admits the indicated source execution. -/
theorem returnsZero_exists (h : Represents s i l) :
    ReturnsZero s i (normalizesToZero l) := by
  induction h with
  | zero h => exact .zero h
  | succ h _ _ => exact .succ h
  | param h => exact .param h
  | mvar h => exact .mvar h
  | max h ha hb iha ihb =>
    simp only [normalizesToZero]
    cases hx : normalizesToZero _ <;> simp_all
    · exact .maxFalse h iha
    · exact .maxTrue h iha ihb
  | imax h _ _ _ ihb => exact .imax h ihb

#print axioms returnsZero_exists
#print axioms returnsZero_exact
#print axioms source_guard_sound
end SourceGuard
end KernelLevels