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
import GcdMoreReplay_gcd_unique
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
theorem gcdmore_auto_int_gcd_def : ∀ (a b:Int), Int.gcd a b=Nat.gcd a.natAbs b.natAbs := by
  intro a b
  exact Replay_gcdmore_upstream_gcd_unique.exportedNegative a.natAbs b.natAbs (Int.gcd a b) (Nat.gcd a.natAbs b.natAbs) ((nGcdIff _ _ _).mpr rfl) ((nGcdIff _ _ _).mpr rfl)

theorem gcdmore_auto_int_gcd_ofnat_negsucc : ∀ (a b:Nat), Int.gcd (a:Int) (Int.negSucc b)=Nat.gcd a (b+1) := by
  intro a b
  exact Replay_gcdmore_upstream_gcd_unique.exportedNegative a (b+1) (Int.gcd (a:Int) (Int.negSucc b)) (Nat.gcd a (b+1)) ((nGcdIff _ _ _).mpr rfl) ((nGcdIff _ _ _).mpr rfl)

theorem gcdmore_auto_int_gcd_negsucc_ofnat : ∀ (a b:Nat), Int.gcd (Int.negSucc a) (b:Int)=Nat.gcd (a+1) b := by
  intro a b
  exact Replay_gcdmore_upstream_gcd_unique.exportedNegative (a+1) b (Int.gcd (Int.negSucc a) (b:Int)) (Nat.gcd (a+1) b) ((nGcdIff _ _ _).mpr rfl) ((nGcdIff _ _ _).mpr rfl)

theorem gcdmore_auto_int_gcd_negsucc_negsucc : ∀ (a b:Nat), Int.gcd (Int.negSucc a) (Int.negSucc b)=Nat.gcd (a+1) (b+1) := by
  intro a b
  exact Replay_gcdmore_upstream_gcd_unique.exportedNegative (a+1) (b+1) (Int.gcd (Int.negSucc a) (Int.negSucc b)) (Nat.gcd (a+1) (b+1)) ((nGcdIff _ _ _).mpr rfl) ((nGcdIff _ _ _).mpr rfl)
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_def
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdmore_auto_int_gcd_def
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.gcd_def"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdmore_auto_int_gcd_def
  unless ax.isEmpty do throwError "Axioms in Int.gcd_def: {ax}"
  logInfo "exact zero-axiom: Int.gcd_def"
  let s ← getConstInfo ``Int.gcd_ofNat_negSucc
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdmore_auto_int_gcd_ofnat_negsucc
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.gcd_ofNat_negSucc"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdmore_auto_int_gcd_ofnat_negsucc
  unless ax.isEmpty do throwError "Axioms in Int.gcd_ofNat_negSucc: {ax}"
  logInfo "exact zero-axiom: Int.gcd_ofNat_negSucc"
  let s ← getConstInfo ``Int.gcd_negSucc_ofNat
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdmore_auto_int_gcd_negsucc_ofnat
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.gcd_negSucc_ofNat"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdmore_auto_int_gcd_negsucc_ofnat
  unless ax.isEmpty do throwError "Axioms in Int.gcd_negSucc_ofNat: {ax}"
  logInfo "exact zero-axiom: Int.gcd_negSucc_ofNat"
  let s ← getConstInfo ``Int.gcd_negSucc_negSucc
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdmore_auto_int_gcd_negsucc_negsucc
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.gcd_negSucc_negSucc"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdmore_auto_int_gcd_negsucc_negsucc
  unless ax.isEmpty do throwError "Axioms in Int.gcd_negSucc_negSucc: {ax}"
  logInfo "exact zero-axiom: Int.gcd_negSucc_negSucc"
