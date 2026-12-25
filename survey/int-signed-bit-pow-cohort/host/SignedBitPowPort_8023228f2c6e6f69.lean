import IntShiftPowSupport
import IntBitExtSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
theorem sbitpow_auto_int_div2_val : ∀ (n:Int), Int.div2 n=n/2 := by
  intro n
  have E : Int.bit (ibodd n) (Int.div2 n)=n :=
    (signedBitValCF _ _).trans ((intAddCommCF _ _).trans (signedBoddAddDiv2CF Replay_parity_auto_b08834f2b77d044a.exportedNegative n))
  have Q := (signedDiv2BitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative (ibodd n) (Int.div2 n)).symm.trans (signedDiv2CF (Int.bit (ibodd n) (Int.div2 n)))
  rw [E] at Q
  exact Q

theorem sbitpow_auto_int_bit_coe_nat : ∀ (b:Bool) (n:Nat), Int.bit b (n:Int)=(Nat.bit b n:Int) := by
  intro b n
  apply itestExtCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
  intro k
  cases k with
  | zero =>
    change itest (Int.bit b (Int.ofNat n)) 0=ntest (Nat.bit b n) 0
    rw [signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,ntestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]
  | succ k =>
    change itest (Int.bit b (Int.ofNat n)) k.succ=ntest (Nat.bit b n) k.succ
    rw [signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,ntestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]
    rfl

theorem sbitpow_auto_int_bit_negsucc : ∀ (b:Bool) (n:Nat), Int.bit b (Int.negSucc n)=Int.negSucc (Nat.bit (!b) n) := by
  intro b n
  apply itestExtCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
  intro k
  cases k with
  | zero =>
    change itest (Int.bit b (Int.negSucc n)) 0=Bool.not (ntest (Nat.bit (!b) n) 0)
    rw [signedTestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,ntestBitZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]
    cases b <;> rfl
  | succ k =>
    change itest (Int.bit b (Int.negSucc n)) k.succ=Bool.not (ntest (Nat.bit (!b) n) k.succ)
    rw [signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative,ntestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative]
    rfl
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.div2_val
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpow_auto_int_div2_val
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.div2_val"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpow_auto_int_div2_val
  unless ax.isEmpty do throwError "Axioms in Int.div2_val: {ax}"
  logInfo "exact zero-axiom: Int.div2_val"
  let s ← getConstInfo ``Int.bit_coe_nat
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpow_auto_int_bit_coe_nat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bit_coe_nat"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpow_auto_int_bit_coe_nat
  unless ax.isEmpty do throwError "Axioms in Int.bit_coe_nat: {ax}"
  logInfo "exact zero-axiom: Int.bit_coe_nat"
  let s ← getConstInfo ``Int.bit_negSucc
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpow_auto_int_bit_negsucc
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bit_negSucc"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpow_auto_int_bit_negsucc
  unless ax.isEmpty do throwError "Axioms in Int.bit_negSucc: {ax}"
  logInfo "exact zero-axiom: Int.bit_negSucc"
