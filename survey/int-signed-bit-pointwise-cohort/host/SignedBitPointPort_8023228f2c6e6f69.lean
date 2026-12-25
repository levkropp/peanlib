import IntBitPointSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
theorem sbitpoint_auto_int_testbit_bitwise : ∀ (f:Bool→Bool→Bool) (m n:Int) (k:Nat), itest (cleanIBitwise f m n) k=f (itest m k) (itest n k) := by
  exact signedPointwiseCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sbitpoint_auto_int_testbit_lor : ∀ (m n:Int) (k:Nat), itest (cleanILor m n) k=(itest m k || itest n k) := by
  exact signedLorPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sbitpoint_auto_int_testbit_land : ∀ (m n:Int) (k:Nat), itest (cleanILand m n) k=(itest m k && itest n k) := by
  exact signedLandPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sbitpoint_auto_int_testbit_ldiff : ∀ (m n:Int) (k:Nat), itest (cleanILdiff m n) k=(itest m k && !(itest n k)) := by
  exact signedLdiffPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem sbitpoint_auto_int_testbit_lxor : ∀ (m n:Int) (k:Nat), itest (cleanIXor m n) k=(xor (itest m k) (itest n k)) := by
  exact signedXorPointCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.testBit_bitwise
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpoint_auto_int_testbit_bitwise
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.testBit_bitwise"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpoint_auto_int_testbit_bitwise
  unless ax.isEmpty do throwError "Axioms in Int.testBit_bitwise: {ax}"
  logInfo "exact zero-axiom: Int.testBit_bitwise"
  let s ← getConstInfo ``Int.testBit_lor
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpoint_auto_int_testbit_lor
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.testBit_lor"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpoint_auto_int_testbit_lor
  unless ax.isEmpty do throwError "Axioms in Int.testBit_lor: {ax}"
  logInfo "exact zero-axiom: Int.testBit_lor"
  let s ← getConstInfo ``Int.testBit_land
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpoint_auto_int_testbit_land
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.testBit_land"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpoint_auto_int_testbit_land
  unless ax.isEmpty do throwError "Axioms in Int.testBit_land: {ax}"
  logInfo "exact zero-axiom: Int.testBit_land"
  let s ← getConstInfo ``Int.testBit_ldiff
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpoint_auto_int_testbit_ldiff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.testBit_ldiff"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpoint_auto_int_testbit_ldiff
  unless ax.isEmpty do throwError "Axioms in Int.testBit_ldiff: {ax}"
  logInfo "exact zero-axiom: Int.testBit_ldiff"
  let s ← getConstInfo ``Int.testBit_lxor
  let t ← getConstInfo ``Peanlib.SignedBits.sbitpoint_auto_int_testbit_lxor
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.testBit_lxor"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitpoint_auto_int_testbit_lxor
  unless ax.isEmpty do throwError "Axioms in Int.testBit_lxor: {ax}"
  logInfo "exact zero-axiom: Int.testBit_lxor"
