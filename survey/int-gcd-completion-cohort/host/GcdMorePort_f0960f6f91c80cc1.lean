import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.NatAbs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Int.AbsoluteValue
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Parity
import IntGcdMoreSupport
import GcdMoreReplay_f0960f6f91c80cc1
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
theorem gcdmore_auto_int_ne_zero_of_gcd : ∀ (x y:Int), Int.gcd x y≠0 → x≠0∨y≠0 := by
  intro x y h
  by_cases hx:x=0
  · by_cases hy:y=0
    · subst x;subst y
      exact False.elim (h (Replay_gcdmore_auto_f0960f6f91c80cc1.exportedNegative (Nat.gcd 0 0) ((nGcdIff _ _ _).mpr rfl)))
    · exact Or.inr hy
  · exact Or.inl hx
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ne_zero_of_gcd
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdmore_auto_int_ne_zero_of_gcd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ne_zero_of_gcd"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdmore_auto_int_ne_zero_of_gcd
  unless ax.isEmpty do throwError "Axioms in Int.ne_zero_of_gcd: {ax}"
  logInfo "exact zero-axiom: Int.ne_zero_of_gcd"
