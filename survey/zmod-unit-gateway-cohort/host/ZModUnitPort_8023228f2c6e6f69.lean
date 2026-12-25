import ZModUnitSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zunit_auto_zmod_prime_ne_zero : ∀ (p q:Nat) [hp:Fact (znatPrime p)] [hq:Fact (znatPrime q)], p≠q→zcast p q≠zzero p := by
  intro p q hp hq h
  exact zmodPrimeNeZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative p q hp.out hq.out h
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.prime_ne_zero
  let t ← getConstInfo ``Peanlib.ZModInt.zunit_auto_zmod_prime_ne_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.prime_ne_zero"
  let ax ← collectAxioms ``Peanlib.ZModInt.zunit_auto_zmod_prime_ne_zero
  unless ax.isEmpty do throwError "Axioms in ZMod.prime_ne_zero: {ax}"
  logInfo "exact zero-axiom: ZMod.prime_ne_zero"
