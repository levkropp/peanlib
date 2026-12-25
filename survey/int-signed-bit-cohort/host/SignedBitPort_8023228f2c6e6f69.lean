import IntBitSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
theorem sbit_auto_int_bodd_bit : ∀ (b:Bool) (n:Int), ibodd (Int.bit b n)=b := by
  exact signedBoddBitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sbit_auto_int_testbit_bit_zero : ∀ (b:Bool) (n:Int), itest (Int.bit b n) 0=b := by
  exact signedBoddBitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sbit_auto_int_testbit_bit_succ : ∀ (m:Nat) (b:Bool) (n:Int), itest (Int.bit b n) m.succ=itest n m := by
  intro m b n
  exact signedTestBitSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative b n m

theorem sbit_auto_int_div2_bit : ∀ (b:Bool) (n:Int), Int.div2 (Int.bit b n)=n := by
  exact signedDiv2BitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.bodd_bit
  let t ← getConstInfo ``Peanlib.SignedBits.sbit_auto_int_bodd_bit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bodd_bit"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbit_auto_int_bodd_bit
  unless ax.isEmpty do throwError "Axioms in Int.bodd_bit: {ax}"
  logInfo "exact zero-axiom: Int.bodd_bit"
  let s ← getConstInfo ``Int.testBit_bit_zero
  let t ← getConstInfo ``Peanlib.SignedBits.sbit_auto_int_testbit_bit_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.testBit_bit_zero"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbit_auto_int_testbit_bit_zero
  unless ax.isEmpty do throwError "Axioms in Int.testBit_bit_zero: {ax}"
  logInfo "exact zero-axiom: Int.testBit_bit_zero"
  let s ← getConstInfo ``Int.testBit_bit_succ
  let t ← getConstInfo ``Peanlib.SignedBits.sbit_auto_int_testbit_bit_succ
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.testBit_bit_succ"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbit_auto_int_testbit_bit_succ
  unless ax.isEmpty do throwError "Axioms in Int.testBit_bit_succ: {ax}"
  logInfo "exact zero-axiom: Int.testBit_bit_succ"
  let s ← getConstInfo ``Int.div2_bit
  let t ← getConstInfo ``Peanlib.SignedBits.sbit_auto_int_div2_bit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.div2_bit"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbit_auto_int_div2_bit
  unless ax.isEmpty do throwError "Axioms in Int.div2_bit: {ax}"
  logInfo "exact zero-axiom: Int.div2_bit"
