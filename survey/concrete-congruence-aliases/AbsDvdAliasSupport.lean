import Mathlib.Data.Nat.ModEq
import AbsDvdSupport
import AbsDvdReplay_60a3985c7f624beb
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

#print axioms Peanlib.SignedMagnitude.absdvd_auto_int_eq_zero_of_abs_lt_dvd
#print axioms Peanlib.SignedMagnitude.absdvd_auto_int_eq_of_mod_eq_of_natabs_sub_lt_natabs
