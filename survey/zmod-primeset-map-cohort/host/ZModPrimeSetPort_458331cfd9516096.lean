import ZModPrimeSetSupport
import Mathlib.Data.Int.Lemmas
import ZModXgcdReplay_458331cfd9516096
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zps_auto_zmod_not_isunit_of_mem_primefactors : ∀ (n p:Nat), Peanlib.ZModPrimeFinite.cleanPrimeSetMem n p→¬zunit n (zcast n p) := by
  exact zprimeSetNonUnitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zps_auto_zmod_unitsmap_def : ∀ (n m:Nat) (h:n∣m), zunitsMapHom Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative m n h=zunitsMapHom Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative m n h := by
  intro n m h
  exact zunitsMapDefCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative m n h
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.not_isUnit_of_mem_primeFactors
  let t ← getConstInfo ``Peanlib.ZModInt.zps_auto_zmod_not_isunit_of_mem_primefactors
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.not_isUnit_of_mem_primeFactors"
  let ax ← collectAxioms ``Peanlib.ZModInt.zps_auto_zmod_not_isunit_of_mem_primefactors
  unless ax.isEmpty do throwError "Axioms in ZMod.not_isUnit_of_mem_primeFactors: {ax}"
  logInfo "exact zero-axiom: ZMod.not_isUnit_of_mem_primeFactors"
  let s ← getConstInfo ``ZMod.unitsMap_def
  let t ← getConstInfo ``Peanlib.ZModInt.zps_auto_zmod_unitsmap_def
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.unitsMap_def"
  let ax ← collectAxioms ``Peanlib.ZModInt.zps_auto_zmod_unitsmap_def
  unless ax.isEmpty do throwError "Axioms in ZMod.unitsMap_def: {ax}"
  logInfo "exact zero-axiom: ZMod.unitsMap_def"
