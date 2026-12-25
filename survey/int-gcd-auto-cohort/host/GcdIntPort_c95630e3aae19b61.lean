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
import IntGcdSupport
import GcdIntReplay_c95630e3aae19b61
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
theorem gcdint_auto_int_dvd_of_dvd_mul_left_of_gcd_one : ∀ (a b c:Int), a∣b*c → Int.gcd a c=1 → a∣b := by
  intro a b c hd hc
  have D:= (dvdMagnitudeCF _ _).mp hd
  rw [natAbsMulCF] at D
  skip
  have H := Replay_gcdint_auto_c95630e3aae19b61.exportedNegative b.natAbs c.natAbs a.natAbs ((nCoprimeIff _ _).mpr hc)
  exact (dvdMagnitudeCF _ _).mpr (((nBiIff (nDvdIff _ _) (nDvdIff _ _)).mp H).mp D)

theorem gcdint_auto_int_dvd_of_dvd_mul_right_of_gcd_one : ∀ (a b c:Int), a∣b*c → Int.gcd a b=1 → a∣c := by
  intro a b c hd hc
  have D:= (dvdMagnitudeCF _ _).mp hd
  rw [natAbsMulCF] at D
  rw [Nat.mul_comm] at D
  have H := Replay_gcdint_auto_c95630e3aae19b61.exportedNegative c.natAbs b.natAbs a.natAbs ((nCoprimeIff _ _).mpr hc)
  exact (dvdMagnitudeCF _ _).mpr (((nBiIff (nDvdIff _ _) (nDvdIff _ _)).mp H).mp D)
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.dvd_of_dvd_mul_left_of_gcd_one
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdint_auto_int_dvd_of_dvd_mul_left_of_gcd_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.dvd_of_dvd_mul_left_of_gcd_one"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdint_auto_int_dvd_of_dvd_mul_left_of_gcd_one
  unless ax.isEmpty do throwError "Axioms in Int.dvd_of_dvd_mul_left_of_gcd_one: {ax}"
  logInfo "exact zero-axiom: Int.dvd_of_dvd_mul_left_of_gcd_one"
  let s ← getConstInfo ``Int.dvd_of_dvd_mul_right_of_gcd_one
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdint_auto_int_dvd_of_dvd_mul_right_of_gcd_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.dvd_of_dvd_mul_right_of_gcd_one"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdint_auto_int_dvd_of_dvd_mul_right_of_gcd_one
  unless ax.isEmpty do throwError "Axioms in Int.dvd_of_dvd_mul_right_of_gcd_one: {ax}"
  logInfo "exact zero-axiom: Int.dvd_of_dvd_mul_right_of_gcd_one"
