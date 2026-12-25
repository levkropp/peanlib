import ZModFactorSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zfactor_auto_zmod_cast_descfactorial : ∀ (n p:Nat), n≤p→zcast p (Nat.descFactorial (p-1) n)=zmul p (zpow p n (zneg p (zone p))) (zcast p (Nat.factorial n)) := by
  intro n p h
  exact zmodDescFactCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative p n h

theorem zfactor_auto_zmod_val_ofnat : ∀ (n a:Nat) [h:a.AtLeastTwo], (zcast n a).val=a%n := by
  intro n a h
  exact zcastValPACF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n a
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.cast_descFactorial
  let t ← getConstInfo ``Peanlib.ZModInt.zfactor_auto_zmod_cast_descfactorial
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.cast_descFactorial"
  let ax ← collectAxioms ``Peanlib.ZModInt.zfactor_auto_zmod_cast_descfactorial
  unless ax.isEmpty do throwError "Axioms in ZMod.cast_descFactorial: {ax}"
  logInfo "exact zero-axiom: ZMod.cast_descFactorial"
  let s ← getConstInfo ``ZMod.val_ofNat
  let t ← getConstInfo ``Peanlib.ZModInt.zfactor_auto_zmod_val_ofnat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_ofNat"
  let ax ← collectAxioms ``Peanlib.ZModInt.zfactor_auto_zmod_val_ofnat
  unless ax.isEmpty do throwError "Axioms in ZMod.val_ofNat: {ax}"
  logInfo "exact zero-axiom: ZMod.val_ofNat"
