import IntShiftPowSupport
import IntBitExtSupport
import Mathlib.Data.Int.Lemmas
import SignedBitPowReplay_2dd5ee3c980d64fa
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
theorem sbitpow_auto_int_shiftleft_eq_mul_pow : ∀ (m:Int) (n:Nat), m<<<(n:Int)=m*Int.ofNat (Nat.pow 2 n) := by
  exact signedShiftPowCF Replay_sbitpow_auto_2dd5ee3c980d64fa.exportedNegative

theorem sbitpow_auto_int_one_shiftleft : ∀ (n:Nat), (1:Int)<<<(n:Int)=Int.ofNat (Nat.pow 2 n) := by
  exact oneShiftPowCF Replay_sbitpow_auto_2dd5ee3c980d64fa.exportedNegative

theorem sbitpow_auto_int_bit_val : ∀ (b:Bool) (n:Int), Int.bit b n=2*n+cond b 1 0 := by
  exact bitValPACF Replay_sbitpow_auto_2dd5ee3c980d64fa.exportedNegative

theorem sbitpow_auto_int_bit_zero : Int.bit false 0=0 := by
  exact bitValPACF Replay_sbitpow_auto_2dd5ee3c980d64fa.exportedNegative false 0
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.shiftLeft_eq_mul_pow
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpow_auto_int_shiftleft_eq_mul_pow
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.shiftLeft_eq_mul_pow"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpow_auto_int_shiftleft_eq_mul_pow
  unless ax.isEmpty do throwError "Axioms in Int.shiftLeft_eq_mul_pow: {ax}"
  logInfo "exact zero-axiom: Int.shiftLeft_eq_mul_pow"
  let s ← getConstInfo ``Int.one_shiftLeft
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpow_auto_int_one_shiftleft
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.one_shiftLeft"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpow_auto_int_one_shiftleft
  unless ax.isEmpty do throwError "Axioms in Int.one_shiftLeft: {ax}"
  logInfo "exact zero-axiom: Int.one_shiftLeft"
  let s ← getConstInfo ``Int.bit_val
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpow_auto_int_bit_val
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bit_val"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpow_auto_int_bit_val
  unless ax.isEmpty do throwError "Axioms in Int.bit_val: {ax}"
  logInfo "exact zero-axiom: Int.bit_val"
  let s ← getConstInfo ``Int.bit_zero
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpow_auto_int_bit_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bit_zero"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpow_auto_int_bit_zero
  unless ax.isEmpty do throwError "Axioms in Int.bit_zero: {ax}"
  logInfo "exact zero-axiom: Int.bit_zero"
