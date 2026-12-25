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
import GcdMoreReplay_3f80740b144d118e
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
theorem gcdmore_auto_int_modeq_cancel_right_div_gcd : ∀ (m a b c:Int), 0<m → Int.ModEq m (a*c) (b*c) → Int.ModEq (m/(Int.gcd m c:Int)) a b := by
  intro m a b c hm h
  let g:=Int.gcd m c
  let q:=m.natAbs/g
  let x:=(b-a).natAbs
  have D := (modeq_auto_int_modeq_iff_dvd m (a*c) (b*c)).mp h
  rw [←subMulCF] at D
  have E := (dvdMagnitudeCF _ _).mp D
  rw [natAbsMulCF] at E
  rw [Nat.mul_comm] at E
  have K := Replay_gcdmore_auto_3f80740b144d118e.exportedNegative m.natAbs c.natAbs g q x ((nltIff _ _).mpr (nonzeroPositiveMagnitudeCF m hm)) 
    ((nGcdIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl) ((nDvdIff _ _).mpr E)
  have F : q ∣ (b-a).natAbs := (nDvdIff _ _).mp K
  apply (modeq_auto_int_modeq_iff_dvd _ _ _).mpr
  apply (dvdMagnitudeCF _ _).mpr
  rw [positiveDivMagnitudeCF _ _ hm]
  exact F

theorem gcdmore_auto_int_modeq_cancel_left_div_gcd : ∀ (m a b c:Int), 0<m → Int.ModEq m (c*a) (c*b) → Int.ModEq (m/(Int.gcd m c:Int)) a b := by
  intro m a b c hm h
  let g:=Int.gcd m c
  let q:=m.natAbs/g
  let x:=(b-a).natAbs
  have D := (modeq_auto_int_modeq_iff_dvd m (c*a) (c*b)).mp h
  rw [←mulSubCF] at D
  have E := (dvdMagnitudeCF _ _).mp D
  rw [natAbsMulCF] at E
  skip
  have K := Replay_gcdmore_auto_3f80740b144d118e.exportedNegative m.natAbs c.natAbs g q x ((nltIff _ _).mpr (nonzeroPositiveMagnitudeCF m hm)) 
    ((nGcdIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl) ((nDvdIff _ _).mpr E)
  have F : q ∣ (b-a).natAbs := (nDvdIff _ _).mp K
  apply (modeq_auto_int_modeq_iff_dvd _ _ _).mpr
  apply (dvdMagnitudeCF _ _).mpr
  rw [positiveDivMagnitudeCF _ _ hm]
  exact F
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.cancel_right_div_gcd
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdmore_auto_int_modeq_cancel_right_div_gcd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.cancel_right_div_gcd"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdmore_auto_int_modeq_cancel_right_div_gcd
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.cancel_right_div_gcd: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.cancel_right_div_gcd"
  let s ← getConstInfo ``Int.ModEq.cancel_left_div_gcd
  let t ← getConstInfo ``Peanlib.SignedMagnitude.gcdmore_auto_int_modeq_cancel_left_div_gcd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.cancel_left_div_gcd"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.gcdmore_auto_int_modeq_cancel_left_div_gcd
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.cancel_left_div_gcd: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.cancel_left_div_gcd"
