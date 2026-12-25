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
import AbsDvdSupport
import AbsDvdReplay_e9fe5239fd0ed232
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem absdvd_auto_int_natabs_le_of_dvd_ne_zero : ∀ (a b:Int), a∣b → b≠0 → a.natAbs≤b.natAbs := by
  intro a b hd hn
  obtain ⟨q,e⟩ := hd
  have hm : b.natAbs=a.natAbs*q.natAbs := (congrArg Int.natAbs e).trans (natAbsMulCF a q)
  have nz : a.natAbs*q.natAbs≠0 := fun z=>hn ((natAbsZeroCF b).mp (hm.trans z))
  have H := Replay_absdvd_auto_e9fe5239fd0ed232.exportedNegative a.natAbs q.natAbs nz
  rw [hm]
  apply Decidable.byContradiction
  intro no
  exact H (fun f _=>no ((negLeIff _ _).mp f))

theorem absdvd_auto_int_le_abs_of_dvd : ∀ (a b:Int), b≠0 → a∣b → a≤iabs b := by
  intro a b hn hd
  obtain ⟨q,e⟩ := hd
  have hm : b.natAbs=a.natAbs*q.natAbs := (congrArg Int.natAbs e).trans (natAbsMulCF a q)
  have nz : a.natAbs*q.natAbs≠0 := fun z=>hn ((natAbsZeroCF b).mp (hm.trans z))
  rw [iabsMagnitude,hm]
  cases a with
  | ofNat d =>
    have H := Replay_absdvd_auto_e9fe5239fd0ed232.exportedNegative d q.natAbs nz
    apply Decidable.byContradiction
    intro no
    exact H (fun f _=>no ((castLeAbsCF _ _).mp ((negLeIff _ _).mp f)))
  | negSucc d =>
    have H := Replay_absdvd_auto_e9fe5239fd0ed232.exportedNegative (d+1) q.natAbs nz
    apply Decidable.byContradiction
    intro no
    exact H (fun _ f=>no ((signedLeBridge (rawNeg (natCode (d+1))) (natCode ((d+1)*q.natAbs)) (Peanis.Analysis.Difference.neg d) (natCode_correct _)).mp f))
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natAbs_le_of_dvd_ne_zero
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdvd_auto_int_natabs_le_of_dvd_ne_zero
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_le_of_dvd_ne_zero"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdvd_auto_int_natabs_le_of_dvd_ne_zero
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_le_of_dvd_ne_zero: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_le_of_dvd_ne_zero"
  let s ← getConstInfo ``Int.le_abs_of_dvd
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdvd_auto_int_le_abs_of_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.le_abs_of_dvd"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdvd_auto_int_le_abs_of_dvd
  unless ax.isEmpty do throwError "Axioms in Int.le_abs_of_dvd: {ax}"
  logInfo "exact zero-axiom: Int.le_abs_of_dvd"
