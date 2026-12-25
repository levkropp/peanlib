import IntBitExtSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
theorem sbitext_auto_int_bitwise_bit : ∀ (f:Bool→Bool→Bool) (a:Bool) (m:Int) (b:Bool) (n:Int), cleanIBitwise f (Int.bit a m) (Int.bit b n)=Int.bit (f a b) (cleanIBitwise f m n) := by
  intro f a m b n
  apply itestExtCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
  intro k
  cases k with
  | zero =>
    rw [signedPointwiseCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]
  | succ k =>
    rw [signedPointwiseCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedPointwiseCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]

theorem sbitext_auto_int_lor_bit : ∀ (a:Bool) (m:Int) (b:Bool) (n:Int), cleanILor (Int.bit a m) (Int.bit b n)=Int.bit (a || b) (cleanILor m n) := by
  intro a m b n
  apply itestExtCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
  intro k
  cases k with
  | zero =>
    rw [signedLorPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]
  | succ k =>
    rw [signedLorPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedLorPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]

theorem sbitext_auto_int_land_bit : ∀ (a:Bool) (m:Int) (b:Bool) (n:Int), cleanILand (Int.bit a m) (Int.bit b n)=Int.bit (a && b) (cleanILand m n) := by
  intro a m b n
  apply itestExtCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
  intro k
  cases k with
  | zero =>
    rw [signedLandPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]
  | succ k =>
    rw [signedLandPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedLandPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]

theorem sbitext_auto_int_ldiff_bit : ∀ (a:Bool) (m:Int) (b:Bool) (n:Int), cleanILdiff (Int.bit a m) (Int.bit b n)=Int.bit (a && !b) (cleanILdiff m n) := by
  intro a m b n
  apply itestExtCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
  intro k
  cases k with
  | zero =>
    rw [signedLdiffPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]
  | succ k =>
    rw [signedLdiffPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedLdiffPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]

theorem sbitext_auto_int_lxor_bit : ∀ (a:Bool) (m:Int) (b:Bool) (n:Int), cleanIXor (Int.bit a m) (Int.bit b n)=Int.bit (xor a b) (cleanIXor m n) := by
  intro a m b n
  apply itestExtCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
  intro k
  cases k with
  | zero =>
    rw [signedXorPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]
  | succ k =>
    rw [signedXorPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedXorPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]

theorem sbitext_auto_int_lnot_bit : ∀ (b:Bool) (n:Int), Int.lnot (Int.bit b n)=Int.bit (!b) (Int.lnot n) := by
  intro b n
  apply itestExtCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
  intro k
  cases k with
  | zero =>
    rw [signedTestBitLnotCF,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]
  | succ k =>
    rw [signedTestBitLnotCF,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,signedTestBitLnotCF]
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.bitwise_bit
  let t ← getConstInfo ``Peanlib.SignedBits.sbitext_auto_int_bitwise_bit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bitwise_bit"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitext_auto_int_bitwise_bit
  unless ax.isEmpty do throwError "Axioms in Int.bitwise_bit: {ax}"
  logInfo "exact zero-axiom: Int.bitwise_bit"
  let s ← getConstInfo ``Int.lor_bit
  let t ← getConstInfo ``Peanlib.SignedBits.sbitext_auto_int_lor_bit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.lor_bit"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitext_auto_int_lor_bit
  unless ax.isEmpty do throwError "Axioms in Int.lor_bit: {ax}"
  logInfo "exact zero-axiom: Int.lor_bit"
  let s ← getConstInfo ``Int.land_bit
  let t ← getConstInfo ``Peanlib.SignedBits.sbitext_auto_int_land_bit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.land_bit"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitext_auto_int_land_bit
  unless ax.isEmpty do throwError "Axioms in Int.land_bit: {ax}"
  logInfo "exact zero-axiom: Int.land_bit"
  let s ← getConstInfo ``Int.ldiff_bit
  let t ← getConstInfo ``Peanlib.SignedBits.sbitext_auto_int_ldiff_bit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ldiff_bit"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitext_auto_int_ldiff_bit
  unless ax.isEmpty do throwError "Axioms in Int.ldiff_bit: {ax}"
  logInfo "exact zero-axiom: Int.ldiff_bit"
  let s ← getConstInfo ``Int.lxor_bit
  let t ← getConstInfo ``Peanlib.SignedBits.sbitext_auto_int_lxor_bit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.lxor_bit"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitext_auto_int_lxor_bit
  unless ax.isEmpty do throwError "Axioms in Int.lxor_bit: {ax}"
  logInfo "exact zero-axiom: Int.lxor_bit"
  let s ← getConstInfo ``Int.lnot_bit
  let t ← getConstInfo ``Peanlib.SignedBits.sbitext_auto_int_lnot_bit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.lnot_bit"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitext_auto_int_lnot_bit
  unless ax.isEmpty do throwError "Axioms in Int.lnot_bit: {ax}"
  logInfo "exact zero-axiom: Int.lnot_bit"
