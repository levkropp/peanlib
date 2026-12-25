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
import AbsDivUniqueSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem absdiv_auto_int_emod_abs : ∀ (a n:Int), a%iabs n=a%n := by
  intro a n
  exact divisorAbsRemCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative a n

theorem absdiv_auto_int_ediv_emod_unique2 : ∀ (x n r q:Int), n≠0 → (x/n=q ∧ x%n=r ↔ r+n*q=x ∧ 0≤r ∧ r<iabs n) := by
  intro x n r q hn
  rw [iabsMagnitude]
  constructor
  · rintro ⟨hq,hr⟩
    subst q;subst r
    exact ⟨(edivDecompose x n).symm,intRemBound x n hn⟩
  · rintro ⟨hd,hr,hu⟩
    exact candidateUniqueCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative hn hd hr hu

theorem absdiv_auto_int_sign_eq_ediv_abs : ∀ (x:Int), x.sign=x/iabs x := by
  intro x
  rw [iabsMagnitude]
  cases x with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k =>
      have E:(0:Int)+Int.ofNat k.succ*1=Int.ofNat k.succ := by
        rw [zeroAddCF]
        exact congrArg Int.ofNat (Nat.mul_one k.succ)
      exact (candidateUniqueCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative (fun h=>Nat.noConfusion ((natAbsZeroCF _).mpr h)) E (Int.ofNat_nonneg 0) (intNatLt.mpr (Nat.succ_pos k))).1.symm
  | negSucc k =>
    have E:(0:Int)+Int.ofNat k.succ*(-1)=Int.negSucc k := by
      rw [zeroAddCF]
      change -(Int.ofNat (k.succ*1))=Int.negSucc k
      rw [Nat.mul_one]
      rfl
    exact (candidateUniqueCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative (fun h=>Nat.noConfusion ((natAbsZeroCF _).mpr h)) E (Int.ofNat_nonneg 0) (intNatLt.mpr (Nat.succ_pos k))).1.symm

theorem absdiv_auto_int_sign_eq_abs_ediv : ∀ (x:Int), x.sign=iabs x/x := by
  intro x
  rw [iabsMagnitude]
  cases x with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k =>
      have E:(0:Int)+Int.ofNat k.succ*1=Int.ofNat k.succ := by
        rw [zeroAddCF]
        exact congrArg Int.ofNat (Nat.mul_one k.succ)
      exact (candidateUniqueCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative (fun h=>Nat.noConfusion ((natAbsZeroCF _).mpr h)) E (Int.ofNat_nonneg 0) (intNatLt.mpr (Nat.succ_pos k))).1.symm
  | negSucc k =>
    have E:(0:Int)+Int.negSucc k*(-1)=Int.ofNat k.succ := by
      rw [zeroAddCF]
      exact congrArg Int.ofNat (Nat.mul_one k.succ)
    exact (candidateUniqueCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative (fun h=>Nat.noConfusion ((natAbsZeroCF _).mpr h)) E (Int.ofNat_nonneg 0) (intNatLt.mpr (Nat.succ_pos k))).1.symm
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.emod_abs
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdiv_auto_int_emod_abs
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.emod_abs"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdiv_auto_int_emod_abs
  unless ax.isEmpty do throwError "Axioms in Int.emod_abs: {ax}"
  logInfo "exact zero-axiom: Int.emod_abs"
  let s ← getConstInfo ``Int.ediv_emod_unique''
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdiv_auto_int_ediv_emod_unique2
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ediv_emod_unique''"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdiv_auto_int_ediv_emod_unique2
  unless ax.isEmpty do throwError "Axioms in Int.ediv_emod_unique'': {ax}"
  logInfo "exact zero-axiom: Int.ediv_emod_unique''"
  let s ← getConstInfo ``Int.sign_eq_ediv_abs'
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdiv_auto_int_sign_eq_ediv_abs
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.sign_eq_ediv_abs'"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdiv_auto_int_sign_eq_ediv_abs
  unless ax.isEmpty do throwError "Axioms in Int.sign_eq_ediv_abs': {ax}"
  logInfo "exact zero-axiom: Int.sign_eq_ediv_abs'"
  let s ← getConstInfo ``Int.sign_eq_abs_ediv
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdiv_auto_int_sign_eq_abs_ediv
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.sign_eq_abs_ediv"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdiv_auto_int_sign_eq_abs_ediv
  unless ax.isEmpty do throwError "Axioms in Int.sign_eq_abs_ediv: {ax}"
  logInfo "exact zero-axiom: Int.sign_eq_abs_ediv"
