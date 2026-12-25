import FinSignedSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.FinSigned
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem finsigned_auto_fin_coe_int_add_eq_mod : ∀ (n:Nat) (a b:Fin n), Int.ofNat (a+b).val=(Int.ofNat a.val+Int.ofNat b.val)%(n:Int) := by
  exact finAddModCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem finsigned_auto_fin_coe_int_sub_eq_mod : ∀ (n:Nat) (a b:Fin n), Int.ofNat (a-b).val=(Int.ofNat a.val-Int.ofNat b.val)%(n:Int) := by
  exact finSubModCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem finsigned_auto_fin_coe_int_add_eq_ite : ∀ (n:Nat) (a b:Fin n), Int.ofNat (a+b).val=if a.val+b.val<n then Int.ofNat a.val+Int.ofNat b.val else Int.ofNat a.val+Int.ofNat b.val-(n:Int) := by
  exact finAddIteCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem finsigned_auto_fin_coe_int_sub_eq_ite : ∀ (n:Nat) (a b:Fin n), Int.ofNat (a-b).val=if b≤a then Int.ofNat a.val-Int.ofNat b.val else Int.ofNat a.val-Int.ofNat b.val+(n:Int) := by
  exact finSubIteCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem finsigned_auto_fin_val_intcast : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (a:Int), (fint n (@NeZero.ne Nat ⟨0⟩ n h) a).val=(a%(n:Int)).toNat := by
  intro n h a
  exact finIntValCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) a
end Peanlib.FinSigned

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Fin.coe_int_add_eq_mod
  let t ← getConstInfo ``Peanlib.FinSigned.finsigned_auto_fin_coe_int_add_eq_mod
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Fin.coe_int_add_eq_mod"
  let ax ← collectAxioms ``Peanlib.FinSigned.finsigned_auto_fin_coe_int_add_eq_mod
  unless ax.isEmpty do throwError "Axioms in Fin.coe_int_add_eq_mod: {ax}"
  logInfo "exact zero-axiom: Fin.coe_int_add_eq_mod"
  let s ← getConstInfo ``Fin.coe_int_sub_eq_mod
  let t ← getConstInfo ``Peanlib.FinSigned.finsigned_auto_fin_coe_int_sub_eq_mod
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Fin.coe_int_sub_eq_mod"
  let ax ← collectAxioms ``Peanlib.FinSigned.finsigned_auto_fin_coe_int_sub_eq_mod
  unless ax.isEmpty do throwError "Axioms in Fin.coe_int_sub_eq_mod: {ax}"
  logInfo "exact zero-axiom: Fin.coe_int_sub_eq_mod"
  let s ← getConstInfo ``Fin.coe_int_add_eq_ite
  let t ← getConstInfo ``Peanlib.FinSigned.finsigned_auto_fin_coe_int_add_eq_ite
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Fin.coe_int_add_eq_ite"
  let ax ← collectAxioms ``Peanlib.FinSigned.finsigned_auto_fin_coe_int_add_eq_ite
  unless ax.isEmpty do throwError "Axioms in Fin.coe_int_add_eq_ite: {ax}"
  logInfo "exact zero-axiom: Fin.coe_int_add_eq_ite"
  let s ← getConstInfo ``Fin.coe_int_sub_eq_ite
  let t ← getConstInfo ``Peanlib.FinSigned.finsigned_auto_fin_coe_int_sub_eq_ite
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Fin.coe_int_sub_eq_ite"
  let ax ← collectAxioms ``Peanlib.FinSigned.finsigned_auto_fin_coe_int_sub_eq_ite
  unless ax.isEmpty do throwError "Axioms in Fin.coe_int_sub_eq_ite: {ax}"
  logInfo "exact zero-axiom: Fin.coe_int_sub_eq_ite"
  let s ← getConstInfo ``Fin.val_intCast
  let t ← getConstInfo ``Peanlib.FinSigned.finsigned_auto_fin_val_intcast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Fin.val_intCast"
  let ax ← collectAxioms ``Peanlib.FinSigned.finsigned_auto_fin_val_intcast
  unless ax.isEmpty do throwError "Axioms in Fin.val_intCast: {ax}"
  logInfo "exact zero-axiom: Fin.val_intCast"
