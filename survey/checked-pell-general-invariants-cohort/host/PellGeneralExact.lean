import PellGeneralSupport
namespace Peanlib.PellGeneralExact
open Peanlib.CheckedQuad Peanlib.CheckedPell Peanlib.PellGeneralSupport
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem exactNeg : ∀ {d : Int}, Int.lt d 0 → ∀ a : Sol d, sx a = 0 ∨ sy a = 0 := negativeZero
theorem exactXNonzero : ∀ {d : Int}, Int.le 0 d → ∀ a : Sol d, sx a ≠ 0 := xNonzero
theorem exactYNonzero : ∀ {d : Int} {a : Sol d}, Int.lt 1 (sx a) → sy a ≠ 0 := yNonzero
theorem exactDPos : ∀ {d : Int} {a : Sol d}, Int.lt 1 (sx a) → Int.lt 0 d := dPositive
theorem exactDNonsquare : ∀ {d : Int} {a : Sol d}, Int.lt 1 (sx a) → ¬ ∃ b : Int, d = b * b := dNonsquare
theorem exactOne : ∀ {d : Int}, d ≠ 0 → ∀ {a : Sol d}, sx a = 1 → a = solOne d := by
  intro d hd a hx
  exact solExt hx (xOneYZero hd hx)
theorem exactTrivial : ∀ {d : Int} {a : Sol d}, (a = solOne d ∨ a = solNegOne d) ↔ sy a = 0 := by
  intro d a
  constructor
  · intro h
    cases h with
    | inl e => exact congrArg sy e
    | inr e => exact congrArg sy e
  · intro h
    cases yZeroXOne h with
    | inl hx => exact Or.inl (solExt hx h)
    | inr hx => exact Or.inr (solExt hx h)
end Peanlib.PellGeneralExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[
    (`Pell.Solution₁.eq_zero_of_d_neg,`Peanlib.PellGeneralExact.exactNeg),
    (`Pell.Solution₁.x_ne_zero,`Peanlib.PellGeneralExact.exactXNonzero),
    (`Pell.Solution₁.y_ne_zero_of_one_lt_x,`Peanlib.PellGeneralExact.exactYNonzero),
    (`Pell.Solution₁.d_pos_of_one_lt_x,`Peanlib.PellGeneralExact.exactDPos),
    (`Pell.Solution₁.d_nonsquare_of_one_lt_x,`Peanlib.PellGeneralExact.exactDNonsquare),
    (`Pell.Solution₁.eq_one_of_x_eq_one,`Peanlib.PellGeneralExact.exactOne),
    (`Pell.Solution₁.eq_one_or_neg_one_iff_y_eq_zero,`Peanlib.PellGeneralExact.exactTrivial)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing original {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "original exact type mismatch {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof depends on axioms: {proof}"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellGeneralExact.exactNeg
#print axioms Peanlib.PellGeneralExact.exactXNonzero
#print axioms Peanlib.PellGeneralExact.exactYNonzero
#print axioms Peanlib.PellGeneralExact.exactDPos
#print axioms Peanlib.PellGeneralExact.exactDNonsquare
#print axioms Peanlib.PellGeneralExact.exactOne
#print axioms Peanlib.PellGeneralExact.exactTrivial
