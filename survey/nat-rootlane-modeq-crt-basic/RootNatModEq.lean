import ModeqPort_0c884883ada34103
import AbsDvdPort_60a3985c7f624beb
import Mathlib.Data.Nat.ModEq
namespace Peanlib.RootNatModEq
open Peanlib.SignedCongr Peanlib.SignedMagnitude
theorem natToSigned (n a b:Nat) : (a%n=b%n) ↔ Int.ModEq (Int.ofNat n) (Int.ofNat a) (Int.ofNat b) := by
  constructor
  · intro h; exact congrArg Int.ofNat h
  · intro h; exact Int.ofNat.inj h
theorem modEqDvd : ∀ {n a b : Nat}, a%n=b%n ↔ (Int.ofNat n) ∣ Int.sub (Int.ofNat b) (Int.ofNat a) := by
  intro n a b
  exact (natToSigned n a b).trans (modeq_auto_int_modeq_iff_dvd (Int.ofNat n) (Int.ofNat a) (Int.ofNat b))
theorem eqOfAbsLt : ∀ {n a b : Nat}, a%n=b%n → iabs (Int.sub (Int.ofNat b) (Int.ofNat a)) < Int.ofNat n → a=b := by
  intro n a b h H
  have D := modEqDvd.mp h
  have E := absdvd_auto_int_eq_zero_of_abs_lt_dvd (Int.ofNat n) (Int.sub (Int.ofNat b) (Int.ofNat a)) D H
  exact Int.ofNat.inj (subZeroEqCF E).symm
end Peanlib.RootNatModEq
#print axioms Peanlib.RootNatModEq.modEqDvd
#print axioms Peanlib.RootNatModEq.eqOfAbsLt
