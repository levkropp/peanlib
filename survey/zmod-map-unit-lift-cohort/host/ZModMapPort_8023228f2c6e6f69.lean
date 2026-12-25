import ZModMapSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zmap_auto_zmod_casthom_surjective : ∀ (n m:Nat), m∣n→∀ b:ZMod m,∃ a:ZMod n,zcastZ n m a=b := by
  exact zcastSurjectiveCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmap_auto_zmod_unitsmap_val : ∀ (n m:Nat) (h:n∣m) (a:zunits m), (zunitsMap Replay_divext_auto_8023228f2c6e6f69.exportedNegative m n h a).val=zcastZ m n a.val := by
  intro n m h a
  exact zunitsMapValCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative m n h a

theorem zmap_auto_zmod_isunit_cast_of_dvd : ∀ (n m:Nat), n∣m→∀ (a:zunits m), zunit n (zcastZ m n a.val) := by
  intro n m h a
  exact zunitCastDvdCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative m n h a
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.castHom_surjective
  let t ← getConstInfo ``Peanlib.ZModInt.zmap_auto_zmod_casthom_surjective
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.castHom_surjective"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmap_auto_zmod_casthom_surjective
  unless ax.isEmpty do throwError "Axioms in ZMod.castHom_surjective: {ax}"
  logInfo "exact zero-axiom: ZMod.castHom_surjective"
  let s ← getConstInfo ``ZMod.unitsMap_val
  let t ← getConstInfo ``Peanlib.ZModInt.zmap_auto_zmod_unitsmap_val
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.unitsMap_val"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmap_auto_zmod_unitsmap_val
  unless ax.isEmpty do throwError "Axioms in ZMod.unitsMap_val: {ax}"
  logInfo "exact zero-axiom: ZMod.unitsMap_val"
  let s ← getConstInfo ``ZMod.isUnit_cast_of_dvd
  let t ← getConstInfo ``Peanlib.ZModInt.zmap_auto_zmod_isunit_cast_of_dvd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.isUnit_cast_of_dvd"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmap_auto_zmod_isunit_cast_of_dvd
  unless ax.isEmpty do throwError "Axioms in ZMod.isUnit_cast_of_dvd: {ax}"
  logInfo "exact zero-axiom: ZMod.isUnit_cast_of_dvd"
