import ZModPowerCoprimeSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zpowcop_auto_zmod_eq_zero_iff_gcd_ne_one : ∀ (a:Int) (p:Nat) [hp:Fact (znatPrime p)], zint p a=zzero p↔a.gcd (p:Int)≠1 := by
  intro a p hp
  exact zmodPrimeGcdCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative a p hp.out

theorem zpowcop_auto_zmod_ne_zero_of_gcd_eq_one : ∀ (a:Int) (p:Nat), znatPrime p→a.gcd (p:Int)=1→zint p a≠zzero p := by
  intro a p hp h z
  exact (zmodPrimeGcdCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative a p hp).mp z h

theorem zpowcop_auto_zmod_eq_zero_of_gcd_ne_one : ∀ (a:Int) (p:Nat), znatPrime p→a.gcd (p:Int)≠1→zint p a=zzero p := by
  intro a p hp
  exact (zmodPrimeGcdCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative a p hp).mpr

theorem zpowcop_auto_zmod_val_pow : ∀ (k n:Nat) (a:ZMod n) [h:Fact (1<n)], Nat.pow a.val k<n→(zpow n k a).val=Nat.pow a.val k := by
  intro k n a h
  exact zmodPowSmallCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n k a h.out

theorem zpowcop_auto_zmod_val_pow_le : ∀ (k n:Nat) [h:Fact (1<n)] (a:ZMod n), (zpow n k a).val≤Nat.pow a.val k := by
  intro k n h a
  exact zmodPowLeCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n k a h.out

theorem zpowcop_auto_zmod_natcast_pow_eq_zero_of_le : ∀ (p m n:Nat), n≤m→zpow (Nat.pow p n) m (zcast (Nat.pow p n) p)=zzero (Nat.pow p n) := by
  exact zmodNatPowZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.eq_zero_iff_gcd_ne_one
  let t ← getConstInfo ``Peanlib.ZModInt.zpowcop_auto_zmod_eq_zero_iff_gcd_ne_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.eq_zero_iff_gcd_ne_one"
  let ax ← collectAxioms ``Peanlib.ZModInt.zpowcop_auto_zmod_eq_zero_iff_gcd_ne_one
  unless ax.isEmpty do throwError "Axioms in ZMod.eq_zero_iff_gcd_ne_one: {ax}"
  logInfo "exact zero-axiom: ZMod.eq_zero_iff_gcd_ne_one"
  let s ← getConstInfo ``ZMod.ne_zero_of_gcd_eq_one
  let t ← getConstInfo ``Peanlib.ZModInt.zpowcop_auto_zmod_ne_zero_of_gcd_eq_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.ne_zero_of_gcd_eq_one"
  let ax ← collectAxioms ``Peanlib.ZModInt.zpowcop_auto_zmod_ne_zero_of_gcd_eq_one
  unless ax.isEmpty do throwError "Axioms in ZMod.ne_zero_of_gcd_eq_one: {ax}"
  logInfo "exact zero-axiom: ZMod.ne_zero_of_gcd_eq_one"
  let s ← getConstInfo ``ZMod.eq_zero_of_gcd_ne_one
  let t ← getConstInfo ``Peanlib.ZModInt.zpowcop_auto_zmod_eq_zero_of_gcd_ne_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.eq_zero_of_gcd_ne_one"
  let ax ← collectAxioms ``Peanlib.ZModInt.zpowcop_auto_zmod_eq_zero_of_gcd_ne_one
  unless ax.isEmpty do throwError "Axioms in ZMod.eq_zero_of_gcd_ne_one: {ax}"
  logInfo "exact zero-axiom: ZMod.eq_zero_of_gcd_ne_one"
  let s ← getConstInfo ``ZMod.val_pow
  let t ← getConstInfo ``Peanlib.ZModInt.zpowcop_auto_zmod_val_pow
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_pow"
  let ax ← collectAxioms ``Peanlib.ZModInt.zpowcop_auto_zmod_val_pow
  unless ax.isEmpty do throwError "Axioms in ZMod.val_pow: {ax}"
  logInfo "exact zero-axiom: ZMod.val_pow"
  let s ← getConstInfo ``ZMod.val_pow_le
  let t ← getConstInfo ``Peanlib.ZModInt.zpowcop_auto_zmod_val_pow_le
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_pow_le"
  let ax ← collectAxioms ``Peanlib.ZModInt.zpowcop_auto_zmod_val_pow_le
  unless ax.isEmpty do throwError "Axioms in ZMod.val_pow_le: {ax}"
  logInfo "exact zero-axiom: ZMod.val_pow_le"
  let s ← getConstInfo ``ZMod.natCast_pow_eq_zero_of_le
  let t ← getConstInfo ``Peanlib.ZModInt.zpowcop_auto_zmod_natcast_pow_eq_zero_of_le
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natCast_pow_eq_zero_of_le"
  let ax ← collectAxioms ``Peanlib.ZModInt.zpowcop_auto_zmod_natcast_pow_eq_zero_of_le
  unless ax.isEmpty do throwError "Axioms in ZMod.natCast_pow_eq_zero_of_le: {ax}"
  logInfo "exact zero-axiom: ZMod.natCast_pow_eq_zero_of_le"
