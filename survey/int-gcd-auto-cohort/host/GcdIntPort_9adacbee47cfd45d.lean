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
import GcdIntReplay_9adacbee47cfd45d
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
theorem gcdint_auto_int_gcd_right_comm : ∀ (a b c:Int), Int.gcd (Int.gcd a b:Int) c = Int.gcd (Int.gcd a c:Int) b := by
  intro a b c
  let A:=a.natAbs;let B:=b.natAbs;let C:=c.natAbs
  let G:=Nat.gcd A B;let H:=Nat.gcd G C
  let X:=Nat.gcd A C;let Y:=Nat.gcd X B
  exact Replay_gcdint_auto_9adacbee47cfd45d.exportedNegative A B C G H X Y ((nGcdIff _ _ _).mpr rfl) ((nGcdIff _ _ _).mpr rfl)
    ((nGcdIff _ _ _).mpr rfl) ((nGcdIff _ _ _).mpr rfl)
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_right_comm
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdint_auto_int_gcd_right_comm
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.gcd_right_comm"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdint_auto_int_gcd_right_comm
  unless ax.isEmpty do throwError "Axioms in Int.gcd_right_comm: {ax}"
  logInfo "exact zero-axiom: Int.gcd_right_comm"
