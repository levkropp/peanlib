import IntBitSupport
import Mathlib.Data.Int.Lemmas
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
theorem sbit_auto_int_bodd_zero : ibodd (0:Int)=false := by
  exact boolFromNatCF (ntestToNatCF Replay_parity_auto_b08834f2b77d044a.exportedNegative 0)

theorem sbit_auto_int_bodd_one : ibodd (1:Int)=true := by
  exact boolFromNatCF (ntestToNatCF Replay_parity_auto_b08834f2b77d044a.exportedNegative 1)

theorem sbit_auto_int_bodd_two : ibodd (2:Int)=false := by
  exact boolFromNatCF (ntestToNatCF Replay_parity_auto_b08834f2b77d044a.exportedNegative 2)

theorem sbit_auto_int_bodd_coe : ∀ n:Nat, ibodd (n:Int)=ntest n 0 := by
  intro n
  apply boolFromNatCF
  exact (ntestToNatCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n).trans (ntestToNatCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n).symm

theorem sbit_auto_int_bodd_add_div2 : ∀ n:Int, cond (ibodd n) 1 0 + 2*Int.div2 n=n := by
  exact signedBoddAddDiv2CF Replay_parity_auto_b08834f2b77d044a.exportedNegative

theorem sbit_auto_int_bit_decomp : ∀ n:Int, Int.bit (ibodd n) (Int.div2 n)=n := by
  intro n
  exact (signedBitValCF _ _).trans ((intAddCommCF _ _).trans (signedBoddAddDiv2CF Replay_parity_auto_b08834f2b77d044a.exportedNegative n))
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.bodd_zero
  let t ← getConstInfo ``Peanlib.SignedBits.sbit_auto_int_bodd_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bodd_zero"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbit_auto_int_bodd_zero
  unless ax.isEmpty do throwError "Axioms in Int.bodd_zero: {ax}"
  logInfo "exact zero-axiom: Int.bodd_zero"
  let s ← getConstInfo ``Int.bodd_one
  let t ← getConstInfo ``Peanlib.SignedBits.sbit_auto_int_bodd_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bodd_one"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbit_auto_int_bodd_one
  unless ax.isEmpty do throwError "Axioms in Int.bodd_one: {ax}"
  logInfo "exact zero-axiom: Int.bodd_one"
  let s ← getConstInfo ``Int.bodd_two
  let t ← getConstInfo ``Peanlib.SignedBits.sbit_auto_int_bodd_two
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bodd_two"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbit_auto_int_bodd_two
  unless ax.isEmpty do throwError "Axioms in Int.bodd_two: {ax}"
  logInfo "exact zero-axiom: Int.bodd_two"
  let s ← getConstInfo ``Int.bodd_coe
  let t ← getConstInfo ``Peanlib.SignedBits.sbit_auto_int_bodd_coe
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bodd_coe"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbit_auto_int_bodd_coe
  unless ax.isEmpty do throwError "Axioms in Int.bodd_coe: {ax}"
  logInfo "exact zero-axiom: Int.bodd_coe"
  let s ← getConstInfo ``Int.bodd_add_div2
  let t ← getConstInfo ``Peanlib.SignedBits.sbit_auto_int_bodd_add_div2
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bodd_add_div2"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbit_auto_int_bodd_add_div2
  unless ax.isEmpty do throwError "Axioms in Int.bodd_add_div2: {ax}"
  logInfo "exact zero-axiom: Int.bodd_add_div2"
  let s ← getConstInfo ``Int.bit_decomp
  let t ← getConstInfo ``Peanlib.SignedBits.sbit_auto_int_bit_decomp
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.bit_decomp"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbit_auto_int_bit_decomp
  unless ax.isEmpty do throwError "Axioms in Int.bit_decomp: {ax}"
  logInfo "exact zero-axiom: Int.bit_decomp"
