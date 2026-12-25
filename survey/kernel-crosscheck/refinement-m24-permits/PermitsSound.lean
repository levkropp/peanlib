import PermitsAuthority
open Lean4Lean PermitsModel PermitsAuthority
namespace PermitsSound
variable {env : VEnv} {U : Nat} {G : List VExpr}
theorem and_sound (h : Instances env U G) (a b:Bool) :
    env.IsDefEq U G (andB (boolSem a) (boolSem b)) (boolSem (a&&b)) B := by
  cases a
  · exact h.andFalse b
  · exact h.andTrue b

theorem first_sound (sig : Sig env) (h : Instances env U G) (f : Form) :
    env.IsDefEq U G (fo (formSem f)) (boolSem (first f)) B := by
  induction f with
  | bot => exact h.firstBot
  | eq a b => exact h.firstEq a b
  | mem a i => exact h.firstMem a i
  | imp a b ih1 ih2 =>
    exact .trans (h.firstImp a b) (.trans (.appDF (.appDF sig.andTy ih1) ih2)
      (and_sound h (first a) (first b)))
  | allN a ih => exact .trans (h.firstAllN a) ih
  | allS a => exact h.firstAllS a

theorem permits_sound (ord : env.Ordered) (sig : Sig env) (h : ∀ r∈finiteRules, env.defeqs r.2)
    (f : Form) :
    env.IsDefEq U G (permits (formSem f)) (boolSem (first f)) B :=
  let hs := instances ord sig (closedRules h)
  .trans (hs.permitsPA f) (first_sound sig hs f)

/-- Every actual true-permits pass requires structural formula proof under
the same exact fixed rule table; no trust in runtime equality result. -/
theorem permits_true_sound (ord : env.Ordered) (sig : Sig env) (h : ∀ r∈finiteRules, env.defeqs r.2)
    (f : Form) (hf : first f = true) :
    env.IsDefEq U G (boolSem true) (permits (formSem f)) B := by
  rw [← hf]; exact .symm (permits_sound ord sig h f)

#print axioms and_sound
#print axioms first_sound
#print axioms permits_sound
#print axioms permits_true_sound
end PermitsSound