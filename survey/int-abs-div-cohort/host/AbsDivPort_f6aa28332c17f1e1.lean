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
import AbsDivReplay_f6aa28332c17f1e1
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem absdiv_auto_int_ediv_eq_zero_of_lt_abs : ∀ (a n:Int), 0≤a → a<iabs n → a/n=0 := by
  intro a n ha hlt
  rw [iabsMagnitude] at hlt
  cases a with
  | negSucc a => cases ha
  | ofNat a =>
    cases n with
    | ofNat d =>
      cases d with
      | zero => exact divZero _
      | succ k =>
        have E:=Peanlib.Compare.splitNat (Nat.succ_pos k) a
        have H: a/(k+1)=0 := by
          have T: (k+1)*(a/(k+1))+a%(k+1)<k+1 := E.symm ▸ intNatLt.mp hlt
          apply Decidable.byContradiction
          intro no
          exact Replay_absdiv_auto_f6aa28332c17f1e1.exportedNegative k (a/(k+1)) (a%(k+1)) (fun _ f=>no (f ((negLeIff _ _).mpr T)))
        exact congrArg Int.ofNat H
    | negSucc k =>
      have E:=Peanlib.Compare.splitNat (Nat.succ_pos k) a
      have H: a/(k+1)=0 := by
        have T: (k+1)*(a/(k+1))+a%(k+1)<k+1 := E.symm ▸ intNatLt.mp hlt
        apply Decidable.byContradiction
        intro no
        exact Replay_absdiv_auto_f6aa28332c17f1e1.exportedNegative k (a/(k+1)) (a%(k+1)) (fun _ f=>no (f ((negLeIff _ _).mpr T)))
      exact congrArg (fun x:Nat=>-(x:Int)) H

theorem absdiv_auto_int_abs_ediv_le_abs : ∀ (a n:Int), iabs (a/n)≤iabs a := by
  intro a n
  rw [iabsMagnitude,iabsMagnitude]
  have bd (a k:Nat) : a/(k+1)≤a := by
    have E:=Peanlib.Compare.splitNat (Nat.succ_pos k) a
    have H: a/(k+1)≤(k+1)*(a/(k+1))+a%(k+1) := by
      apply Decidable.byContradiction
      intro no
      exact Replay_absdiv_auto_f6aa28332c17f1e1.exportedNegative k (a/(k+1)) (a%(k+1)) (fun f _=>no ((negLeIff _ _).mp f))
    exact (congrArg (fun n=>a/(k+1)≤n) E).mp H
  apply (castLeAbsCF _ _).mp
  cases a with
  | ofNat a =>
    cases n with
    | ofNat d =>
      cases d with
      | zero =>
        change (Int.ofNat a / (0:Int)).natAbs ≤ a
        rw [divZero]; exact Nat.zero_le _
      | succ k => exact bd a k
    | negSucc k =>
      change (-(Int.ofNat (a/(k+1)))).natAbs≤a
      exact (natAbsNegOfNatCF (a/(k+1))).symm ▸ bd a k
  | negSucc a =>
    cases n with
    | ofNat d =>
      cases d with
      | zero =>
        change (Int.negSucc a / (0:Int)).natAbs ≤ a+1
        rw [divZero];exact Nat.zero_le _
      | succ k => exact Nat.succ_le_succ (bd a k)
    | negSucc k => exact Nat.succ_le_succ (bd a k)
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ediv_eq_zero_of_lt_abs
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdiv_auto_int_ediv_eq_zero_of_lt_abs
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ediv_eq_zero_of_lt_abs"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdiv_auto_int_ediv_eq_zero_of_lt_abs
  unless ax.isEmpty do throwError "Axioms in Int.ediv_eq_zero_of_lt_abs: {ax}"
  logInfo "exact zero-axiom: Int.ediv_eq_zero_of_lt_abs"
  let s ← getConstInfo ``Int.abs_ediv_le_abs
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdiv_auto_int_abs_ediv_le_abs
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.abs_ediv_le_abs"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdiv_auto_int_abs_ediv_le_abs
  unless ax.isEmpty do throwError "Axioms in Int.abs_ediv_le_abs: {ax}"
  logInfo "exact zero-axiom: Int.abs_ediv_le_abs"
