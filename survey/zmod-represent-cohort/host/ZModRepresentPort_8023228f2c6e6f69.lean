import ZModRepresentSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zrep_auto_zmod_cast_id : ∀ (n:Nat) (a:ZMod n), zcastZ n n a=a := by
  exact zcastIdCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_cast_injective_of_le : ∀ (m n:Nat) [h : @NeZero Nat ⟨0⟩ m], m≤n→∀ (a b:ZMod m), zcastZ m n a=zcastZ m n b→a=b := by
  intro m n h le
  exact zcastInjectiveCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative m n (@NeZero.ne Nat ⟨0⟩ m h) le

theorem zrep_auto_zmod_cast_zmod_eq_zero_iff_of_le : ∀ (m n:Nat) [h : @NeZero Nat ⟨0⟩ m], m≤n→∀ (a:ZMod m), zcastZ m n a=zzero n↔a=zzero m := by
  intro m n h le a
  exact zcastEqZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative m n (@NeZero.ne Nat ⟨0⟩ m h) le a

theorem zrep_auto_zmod_cast_cast_zmod_of_le : ∀ (m n:Nat) [h : @NeZero Nat ⟨0⟩ m], m≤n→∀ (a:ZMod m), zcastZ n m (zcastZ m n a)=a := by
  intro m n h le a
  exact zcastCastCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative m n (@NeZero.ne Nat ⟨0⟩ m h) le a

theorem zrep_auto_zmod_val_injective : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (a b:ZMod n), a.val=b.val→a=b := by
  intro n h
  exact zmodValInjCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h)

theorem zrep_auto_zmod_natcast_tonat : ∀ (n:Nat) (a:Int), 0≤a→zcast n a.toNat=zint n a := by
  exact natCastToNatCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_natcast_eq_iff : ∀ (n a:Nat) (z:ZMod n) [h : @NeZero Nat ⟨0⟩ n], zcast n a=z↔∃ k:Nat,a=z.val+n*k := by
  intro n a z h
  exact zcastNatEqDecompCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n a z (@NeZero.ne Nat ⟨0⟩ n h)

theorem zrep_auto_zmod_cast_add_eq_ite : ∀ (n:Nat) (a b:ZMod n), zout n (zadd n a b)=if (n:Int)≤zout n a+zout n b then zout n a+zout n b-(n:Int) else zout n a+zout n b := by
  exact castAddIteCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_natcast_self_prime : ∀ (n:Nat), zadd n.succ (zcast n.succ n) (zone n.succ)=zzero n.succ := by
  exact zmodCastAddSelfSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_one_eq_zero_iff : ∀ (n:Nat), zone n=zzero n↔n=1 := by
  exact zmodOneZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_subsingleton_iff : ∀ (n:Nat), Subsingleton (ZMod n)↔n=1 := by
  exact zmodSubsingletonCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_nontrivial_iff : ∀ (n:Nat), Nontrivial (ZMod n)↔n≠1 := by
  exact zmodNontrivialCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_val_neg_one : ∀ (n:Nat), (zneg n.succ (zone n.succ)).val=n := by
  exact zmodValNegOneCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_neg_one_ne_one : ∀ (n:Nat) [h:Fact (2<n)], zneg n (zone n)≠zone n := by
  intro n h
  exact zmodNegOneNeOneCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n h.out

theorem zrep_auto_zmod_neg_eq_self_iff : ∀ (n:Nat) (a:ZMod n), zneg n a=a↔a=zzero n∨2*a.val=n := by
  exact znegSelfIffCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_neg_eq_self_mod_two : ∀ (a:ZMod 2), zneg 2 a=a := by
  exact zmodTwoNegCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_natabs_mod_two : ∀ (a:Int), zcast 2 a.natAbs=zint 2 a := by
  exact zmodNatAbsTwoCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_intcast_abs_mod_two : ∀ (a:Int), zint 2 (iabsCF a)=zint 2 a := by
  exact zmodAbsTwoCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_ne_neg_self : ∀ (n:Nat), (∃ k:Nat,n=2*k+1)→∀ (a:ZMod n), a≠zzero n→a≠zneg n a := by
  exact zmodNeNegOddCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zrep_auto_zmod_add_self_eq_zero_iff_eq_zero : ∀ (n:Nat), (∃ k:Nat,n=2*k+1)→∀ (a:ZMod n), zadd n a a=zzero n↔a=zzero n := by
  exact zmodAddSelfOddCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.cast_id
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_cast_id
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.cast_id"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_cast_id
  unless ax.isEmpty do throwError "Axioms in ZMod.cast_id: {ax}"
  logInfo "exact zero-axiom: ZMod.cast_id"
  let s ← getConstInfo ``ZMod.cast_injective_of_le
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_cast_injective_of_le
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.cast_injective_of_le"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_cast_injective_of_le
  unless ax.isEmpty do throwError "Axioms in ZMod.cast_injective_of_le: {ax}"
  logInfo "exact zero-axiom: ZMod.cast_injective_of_le"
  let s ← getConstInfo ``ZMod.cast_zmod_eq_zero_iff_of_le
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_cast_zmod_eq_zero_iff_of_le
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.cast_zmod_eq_zero_iff_of_le"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_cast_zmod_eq_zero_iff_of_le
  unless ax.isEmpty do throwError "Axioms in ZMod.cast_zmod_eq_zero_iff_of_le: {ax}"
  logInfo "exact zero-axiom: ZMod.cast_zmod_eq_zero_iff_of_le"
  let s ← getConstInfo ``ZMod.cast_cast_zmod_of_le
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_cast_cast_zmod_of_le
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.cast_cast_zmod_of_le"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_cast_cast_zmod_of_le
  unless ax.isEmpty do throwError "Axioms in ZMod.cast_cast_zmod_of_le: {ax}"
  logInfo "exact zero-axiom: ZMod.cast_cast_zmod_of_le"
  let s ← getConstInfo ``ZMod.val_injective
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_val_injective
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_injective"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_val_injective
  unless ax.isEmpty do throwError "Axioms in ZMod.val_injective: {ax}"
  logInfo "exact zero-axiom: ZMod.val_injective"
  let s ← getConstInfo ``ZMod.natCast_toNat
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_natcast_tonat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natCast_toNat"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_natcast_tonat
  unless ax.isEmpty do throwError "Axioms in ZMod.natCast_toNat: {ax}"
  logInfo "exact zero-axiom: ZMod.natCast_toNat"
  let s ← getConstInfo ``ZMod.natCast_eq_iff
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_natcast_eq_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natCast_eq_iff"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_natcast_eq_iff
  unless ax.isEmpty do throwError "Axioms in ZMod.natCast_eq_iff: {ax}"
  logInfo "exact zero-axiom: ZMod.natCast_eq_iff"
  let s ← getConstInfo ``ZMod.cast_add_eq_ite
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_cast_add_eq_ite
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.cast_add_eq_ite"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_cast_add_eq_ite
  unless ax.isEmpty do throwError "Axioms in ZMod.cast_add_eq_ite: {ax}"
  logInfo "exact zero-axiom: ZMod.cast_add_eq_ite"
  let s ← getConstInfo ``ZMod.natCast_self'
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_natcast_self_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natCast_self'"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_natcast_self_prime
  unless ax.isEmpty do throwError "Axioms in ZMod.natCast_self': {ax}"
  logInfo "exact zero-axiom: ZMod.natCast_self'"
  let s ← getConstInfo ``ZMod.one_eq_zero_iff
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_one_eq_zero_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.one_eq_zero_iff"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_one_eq_zero_iff
  unless ax.isEmpty do throwError "Axioms in ZMod.one_eq_zero_iff: {ax}"
  logInfo "exact zero-axiom: ZMod.one_eq_zero_iff"
  let s ← getConstInfo ``ZMod.subsingleton_iff
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_subsingleton_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.subsingleton_iff"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_subsingleton_iff
  unless ax.isEmpty do throwError "Axioms in ZMod.subsingleton_iff: {ax}"
  logInfo "exact zero-axiom: ZMod.subsingleton_iff"
  let s ← getConstInfo ``ZMod.nontrivial_iff
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_nontrivial_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.nontrivial_iff"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_nontrivial_iff
  unless ax.isEmpty do throwError "Axioms in ZMod.nontrivial_iff: {ax}"
  logInfo "exact zero-axiom: ZMod.nontrivial_iff"
  let s ← getConstInfo ``ZMod.val_neg_one
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_val_neg_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_neg_one"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_val_neg_one
  unless ax.isEmpty do throwError "Axioms in ZMod.val_neg_one: {ax}"
  logInfo "exact zero-axiom: ZMod.val_neg_one"
  let s ← getConstInfo ``ZMod.neg_one_ne_one
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_neg_one_ne_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.neg_one_ne_one"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_neg_one_ne_one
  unless ax.isEmpty do throwError "Axioms in ZMod.neg_one_ne_one: {ax}"
  logInfo "exact zero-axiom: ZMod.neg_one_ne_one"
  let s ← getConstInfo ``ZMod.neg_eq_self_iff
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_neg_eq_self_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.neg_eq_self_iff"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_neg_eq_self_iff
  unless ax.isEmpty do throwError "Axioms in ZMod.neg_eq_self_iff: {ax}"
  logInfo "exact zero-axiom: ZMod.neg_eq_self_iff"
  let s ← getConstInfo ``ZMod.neg_eq_self_mod_two
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_neg_eq_self_mod_two
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.neg_eq_self_mod_two"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_neg_eq_self_mod_two
  unless ax.isEmpty do throwError "Axioms in ZMod.neg_eq_self_mod_two: {ax}"
  logInfo "exact zero-axiom: ZMod.neg_eq_self_mod_two"
  let s ← getConstInfo ``ZMod.natAbs_mod_two
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_natabs_mod_two
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natAbs_mod_two"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_natabs_mod_two
  unless ax.isEmpty do throwError "Axioms in ZMod.natAbs_mod_two: {ax}"
  logInfo "exact zero-axiom: ZMod.natAbs_mod_two"
  let s ← getConstInfo ``ZMod.intCast_abs_mod_two
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_intcast_abs_mod_two
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_abs_mod_two"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_intcast_abs_mod_two
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_abs_mod_two: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_abs_mod_two"
  let s ← getConstInfo ``ZMod.ne_neg_self
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_ne_neg_self
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.ne_neg_self"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_ne_neg_self
  unless ax.isEmpty do throwError "Axioms in ZMod.ne_neg_self: {ax}"
  logInfo "exact zero-axiom: ZMod.ne_neg_self"
  let s ← getConstInfo ``ZMod.add_self_eq_zero_iff_eq_zero
  let t ← getConstInfo ``Peanlib.ZModInt.zrep_auto_zmod_add_self_eq_zero_iff_eq_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.add_self_eq_zero_iff_eq_zero"
  let ax ← collectAxioms ``Peanlib.ZModInt.zrep_auto_zmod_add_self_eq_zero_iff_eq_zero
  unless ax.isEmpty do throwError "Axioms in ZMod.add_self_eq_zero_iff_eq_zero: {ax}"
  logInfo "exact zero-axiom: ZMod.add_self_eq_zero_iff_eq_zero"
