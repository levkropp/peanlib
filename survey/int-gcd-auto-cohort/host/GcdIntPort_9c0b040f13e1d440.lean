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
import GcdIntReplay_9c0b040f13e1d440
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
theorem gcdint_auto_int_gcd_eq_one_of_gcd_mul_right_eq_one_left : ∀ (a:Int) (m n:Nat), Int.gcd a ((m:Int)*(n:Int))=1 → Int.gcd a (m:Int)=1 := by
  intro a m n h
  have hc:Nat.Coprime a.natAbs (m*n):=h
  have D:m∣m*n:=⟨n,rfl⟩
  exact (nCoprimeIff _ _).mp (Replay_gcdint_auto_9c0b040f13e1d440.exportedNegative a.natAbs m (m*n) ((nDvdIff _ _).mpr D) ((nCoprimeIff _ _).mpr hc))

theorem gcdint_auto_int_gcd_eq_one_of_gcd_mul_right_eq_one_right : ∀ (a:Int) (m n:Nat), Int.gcd a ((m:Int)*(n:Int))=1 → Int.gcd a (n:Int)=1 := by
  intro a m n h
  have hc:Nat.Coprime a.natAbs (m*n):=h
  have D:n∣m*n:=⟨m,Nat.mul_comm m n⟩
  exact (nCoprimeIff _ _).mp (Replay_gcdint_auto_9c0b040f13e1d440.exportedNegative a.natAbs n (m*n) ((nDvdIff _ _).mpr D) ((nCoprimeIff _ _).mpr hc))
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_eq_one_of_gcd_mul_right_eq_one_left
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdint_auto_int_gcd_eq_one_of_gcd_mul_right_eq_one_left
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.gcd_eq_one_of_gcd_mul_right_eq_one_left"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdint_auto_int_gcd_eq_one_of_gcd_mul_right_eq_one_left
  unless ax.isEmpty do throwError "Axioms in Int.gcd_eq_one_of_gcd_mul_right_eq_one_left: {ax}"
  logInfo "exact zero-axiom: Int.gcd_eq_one_of_gcd_mul_right_eq_one_left"
  let s ← getConstInfo ``Int.gcd_eq_one_of_gcd_mul_right_eq_one_right
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdint_auto_int_gcd_eq_one_of_gcd_mul_right_eq_one_right
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.gcd_eq_one_of_gcd_mul_right_eq_one_right"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdint_auto_int_gcd_eq_one_of_gcd_mul_right_eq_one_right
  unless ax.isEmpty do throwError "Axioms in Int.gcd_eq_one_of_gcd_mul_right_eq_one_right: {ax}"
  logInfo "exact zero-axiom: Int.gcd_eq_one_of_gcd_mul_right_eq_one_right"
