import ZModFactorSupport
import Mathlib.Data.Int.Lemmas
import ZModXgcdReplay_458331cfd9516096
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zfactor_auto_zmod_isunit_natcast_iff_not_dvd_pow : ∀ (p d a:Nat), znatPrime p→0<d→(zunit (Nat.pow p d) (zcast (Nat.pow p d) a)↔¬p∣a) := by
  exact zunitPrimePowerCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zfactor_auto_zmod_val_unit_prime : ∀ (a:ZMod 0), zunit 0 a↔a.val=1 := by
  exact zvalUnitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zfactor_auto_zmod_eq_one_of_isunit_natcast : ∀ (a:Nat), zunit 0 (zcast 0 a)→a=1 := by
  exact zunitNatZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zfactor_auto_nat_prime_dvd_mul : ∀ (p a b:Nat), znatPrime p→(p∣a*b↔p∣a∨p∣b) := by
  exact primeDvdMulIffXCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zfactor_auto_nat_prime_not_dvd_mul : ∀ (p a b:Nat), znatPrime p→(¬p∣a)→(¬p∣b)→¬p∣a*b := by
  intro p a b hp ha hb h
  cases primeDvdMulXCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative p a b hp h with
  | inl e => exact ha e
  | inr e => exact hb e

theorem zfactor_auto_nat_prime_coprime_iff_not_dvd : ∀ (p n:Nat), znatPrime p→(Nat.gcd p n=1↔¬p∣n) := by
  exact primeCoprimeIffXCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zfactor_auto_nat_prime_dvd_mul_of_dvd_ne : ∀ (p q n:Nat), p≠q→znatPrime p→znatPrime q→p∣n→q∣n→p*q∣n := by
  exact primeDvdMulDistinctXCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.isUnit_natCast_iff_not_dvd_pow
  let t ← getConstInfo ``Peanlib.ZModInt.zfactor_auto_zmod_isunit_natcast_iff_not_dvd_pow
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.isUnit_natCast_iff_not_dvd_pow"
  let ax ← collectAxioms ``Peanlib.ZModInt.zfactor_auto_zmod_isunit_natcast_iff_not_dvd_pow
  unless ax.isEmpty do throwError "Axioms in ZMod.isUnit_natCast_iff_not_dvd_pow: {ax}"
  logInfo "exact zero-axiom: ZMod.isUnit_natCast_iff_not_dvd_pow"
  let s ← getConstInfo ``ZMod.val_unit'
  let t ← getConstInfo ``Peanlib.ZModInt.zfactor_auto_zmod_val_unit_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_unit'"
  let ax ← collectAxioms ``Peanlib.ZModInt.zfactor_auto_zmod_val_unit_prime
  unless ax.isEmpty do throwError "Axioms in ZMod.val_unit': {ax}"
  logInfo "exact zero-axiom: ZMod.val_unit'"
  let s ← getConstInfo ``ZMod.eq_one_of_isUnit_natCast
  let t ← getConstInfo ``Peanlib.ZModInt.zfactor_auto_zmod_eq_one_of_isunit_natcast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.eq_one_of_isUnit_natCast"
  let ax ← collectAxioms ``Peanlib.ZModInt.zfactor_auto_zmod_eq_one_of_isunit_natcast
  unless ax.isEmpty do throwError "Axioms in ZMod.eq_one_of_isUnit_natCast: {ax}"
  logInfo "exact zero-axiom: ZMod.eq_one_of_isUnit_natCast"
  let s ← getConstInfo ``Nat.Prime.dvd_mul
  let t ← getConstInfo ``Peanlib.ZModInt.zfactor_auto_nat_prime_dvd_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.Prime.dvd_mul"
  let ax ← collectAxioms ``Peanlib.ZModInt.zfactor_auto_nat_prime_dvd_mul
  unless ax.isEmpty do throwError "Axioms in Nat.Prime.dvd_mul: {ax}"
  logInfo "exact zero-axiom: Nat.Prime.dvd_mul"
  let s ← getConstInfo ``Nat.Prime.not_dvd_mul
  let t ← getConstInfo ``Peanlib.ZModInt.zfactor_auto_nat_prime_not_dvd_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.Prime.not_dvd_mul"
  let ax ← collectAxioms ``Peanlib.ZModInt.zfactor_auto_nat_prime_not_dvd_mul
  unless ax.isEmpty do throwError "Axioms in Nat.Prime.not_dvd_mul: {ax}"
  logInfo "exact zero-axiom: Nat.Prime.not_dvd_mul"
  let s ← getConstInfo ``Nat.Prime.coprime_iff_not_dvd
  let t ← getConstInfo ``Peanlib.ZModInt.zfactor_auto_nat_prime_coprime_iff_not_dvd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.Prime.coprime_iff_not_dvd"
  let ax ← collectAxioms ``Peanlib.ZModInt.zfactor_auto_nat_prime_coprime_iff_not_dvd
  unless ax.isEmpty do throwError "Axioms in Nat.Prime.coprime_iff_not_dvd: {ax}"
  logInfo "exact zero-axiom: Nat.Prime.coprime_iff_not_dvd"
  let s ← getConstInfo ``Nat.Prime.dvd_mul_of_dvd_ne
  let t ← getConstInfo ``Peanlib.ZModInt.zfactor_auto_nat_prime_dvd_mul_of_dvd_ne
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.Prime.dvd_mul_of_dvd_ne"
  let ax ← collectAxioms ``Peanlib.ZModInt.zfactor_auto_nat_prime_dvd_mul_of_dvd_ne
  unless ax.isEmpty do throwError "Axioms in Nat.Prime.dvd_mul_of_dvd_ne: {ax}"
  logInfo "exact zero-axiom: Nat.Prime.dvd_mul_of_dvd_ne"
