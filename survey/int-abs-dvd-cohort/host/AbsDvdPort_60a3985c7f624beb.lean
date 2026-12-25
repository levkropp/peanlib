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
import AbsDvdReplay_60a3985c7f624beb
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem absdvd_auto_int_eq_zero_of_abs_lt_dvd : ∀ (a b:Int), a∣b → iabs b<a → b=0 := by
  intro a b hd hlt
  obtain ⟨q,e⟩ := hd
  have hm : b.natAbs=a.natAbs*q.natAbs := (congrArg Int.natAbs e).trans (natAbsMulCF a q)
  rw [iabsMagnitude,hm] at hlt
  cases a with
  | ofNat d =>
    have H := Replay_absdvd_auto_60a3985c7f624beb.exportedNegative d q.natAbs
    have h := (negLeIff _ _).mpr (intNatLt.mp hlt)
    apply Decidable.byContradiction
    intro no
    exact H (fun f _=>no ((natAbsZeroCF b).mp (hm.trans (f h))))
  | negSucc d =>
    have H := Replay_absdvd_auto_60a3985c7f624beb.exportedNegative (d+1) q.natAbs
    have h := (ltBridge (natCode ((d+1)*q.natAbs)) (rawNeg (natCode (d+1))) (natCode_correct _) (Peanis.Analysis.Difference.neg d)).mpr hlt
    apply Decidable.byContradiction
    intro no
    exact H (fun _ f=>no ((natAbsZeroCF b).mp (hm.trans (f h))))

theorem absdvd_auto_int_eq_of_mod_eq_of_natabs_sub_lt_natabs : ∀ (a n r:Int), a%n=r → (a-r).natAbs<n.natAbs → a=r := by
  intro a n r he hlt
  have E := edivDecompose a n
  rw [he] at E
  have hd : a-r=n*(a/n) := (congrArg (fun x=>x-r) E).trans (addSubCancelCF r (n*(a/n)))
  have hm : (a-r).natAbs=n.natAbs*(a/n).natAbs := (congrArg Int.natAbs hd).trans (natAbsMulCF n (a/n))
  rw [hm] at hlt
  have H := Replay_absdvd_auto_60a3985c7f624beb.exportedNegative n.natAbs (a/n).natAbs
  apply Decidable.byContradiction
  intro no
  exact H (fun f _=>no (subZeroEqCF ((natAbsZeroCF (a-r)).mp (hm.trans (f ((negLeIff _ _).mpr hlt))))))
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.eq_zero_of_abs_lt_dvd
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdvd_auto_int_eq_zero_of_abs_lt_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.eq_zero_of_abs_lt_dvd"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdvd_auto_int_eq_zero_of_abs_lt_dvd
  unless ax.isEmpty do throwError "Axioms in Int.eq_zero_of_abs_lt_dvd: {ax}"
  logInfo "exact zero-axiom: Int.eq_zero_of_abs_lt_dvd"
  let s ← getConstInfo ``Int.eq_of_mod_eq_of_natAbs_sub_lt_natAbs
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdvd_auto_int_eq_of_mod_eq_of_natabs_sub_lt_natabs
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.eq_of_mod_eq_of_natAbs_sub_lt_natAbs"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdvd_auto_int_eq_of_mod_eq_of_natabs_sub_lt_natabs
  unless ax.isEmpty do throwError "Axioms in Int.eq_of_mod_eq_of_natAbs_sub_lt_natAbs: {ax}"
  logInfo "exact zero-axiom: Int.eq_of_mod_eq_of_natAbs_sub_lt_natAbs"
