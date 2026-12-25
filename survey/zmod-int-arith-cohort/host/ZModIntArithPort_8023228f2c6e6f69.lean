import ZModIntArithSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zmodarith_auto_zmod_intcast_cast_add : ∀ (n:Nat) (x y:ZMod n), zout n (zadd n x y)=(zout n x+zout n y)%(n:Int) := by
  exact castAddRealizeCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmodarith_auto_zmod_intcast_cast_mul : ∀ (n:Nat) (x y:ZMod n), zout n (zmul n x y)=(zout n x*zout n y)%(n:Int) := by
  exact castMulRealizeCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmodarith_auto_zmod_intcast_cast_sub : ∀ (n:Nat) (x y:ZMod n), zout n (zsub n x y)=(zout n x-zout n y)%(n:Int) := by
  exact castSubRealizeCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmodarith_auto_zmod_intcast_cast_neg : ∀ (n:Nat) (x:ZMod n), zout n (zneg n x)=(-zout n x)%(n:Int) := by
  exact castNegRealizeCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmodarith_auto_zmod_val_ne_zero : ∀ (n:Nat) (a:ZMod n), a.val≠0 ↔ a≠zzero n := by
  intro n a
  exact ⟨fun h e=>h ((valZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n a).mpr e),fun h e=>h ((valZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n a).mp e)⟩

theorem zmodarith_auto_zmod_val_pos : ∀ (n:Nat) (a:ZMod n), 0<a.val ↔ a≠zzero n := by
  intro n a
  exact ⟨fun h e=>Nat.ne_of_gt h ((valZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n a).mpr e),fun h=>Nat.pos_of_ne_zero (fun e=>h ((valZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n a).mp e))⟩

theorem zmodarith_auto_zmod_intcast_eq_zero_iff_even : ∀ (n:Int), zint 2 n=zzero 2 ↔ ∃ q:Int,n=q+q := by
  exact intEvenCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmodarith_auto_zmod_natcast_eq_zero_iff_even : ∀ (n:Nat), zcast 2 n=zzero 2 ↔ ∃ q:Nat,n=q+q := by
  exact natEvenCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmodarith_auto_zmod_intcast_eq_one_iff_odd : ∀ (n:Int), zint 2 n=zone 2 ↔ ∃ q:Int,n=2*q+1 := by
  exact intOddCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmodarith_auto_zmod_natcast_eq_one_iff_odd : ∀ (n:Nat), zcast 2 n=zone 2 ↔ ∃ q:Nat,n=2*q+1 := by
  exact natOddCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmodarith_auto_zmod_natcast_ne_zero_iff_odd : ∀ (n:Nat), zcast 2 n≠zzero 2 ↔ ∃ q:Nat,n=2*q+1 := by
  exact natOddNeZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_parity_auto_b08834f2b77d044a.exportedNegative
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.intCast_cast_add
  let t ← getConstInfo ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_cast_add
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_cast_add"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_cast_add
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_cast_add: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_cast_add"
  let s ← getConstInfo ``ZMod.intCast_cast_mul
  let t ← getConstInfo ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_cast_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_cast_mul"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_cast_mul
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_cast_mul: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_cast_mul"
  let s ← getConstInfo ``ZMod.intCast_cast_sub
  let t ← getConstInfo ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_cast_sub
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_cast_sub"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_cast_sub
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_cast_sub: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_cast_sub"
  let s ← getConstInfo ``ZMod.intCast_cast_neg
  let t ← getConstInfo ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_cast_neg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_cast_neg"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_cast_neg
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_cast_neg: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_cast_neg"
  let s ← getConstInfo ``ZMod.val_ne_zero
  let t ← getConstInfo ``Peanlib.ZModInt.zmodarith_auto_zmod_val_ne_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_ne_zero"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodarith_auto_zmod_val_ne_zero
  unless ax.isEmpty do throwError "Axioms in ZMod.val_ne_zero: {ax}"
  logInfo "exact zero-axiom: ZMod.val_ne_zero"
  let s ← getConstInfo ``ZMod.val_pos
  let t ← getConstInfo ``Peanlib.ZModInt.zmodarith_auto_zmod_val_pos
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_pos"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodarith_auto_zmod_val_pos
  unless ax.isEmpty do throwError "Axioms in ZMod.val_pos: {ax}"
  logInfo "exact zero-axiom: ZMod.val_pos"
  let s ← getConstInfo ``ZMod.intCast_eq_zero_iff_even
  let t ← getConstInfo ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_eq_zero_iff_even
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_eq_zero_iff_even"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_eq_zero_iff_even
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_eq_zero_iff_even: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_eq_zero_iff_even"
  let s ← getConstInfo ``ZMod.natCast_eq_zero_iff_even
  let t ← getConstInfo ``Peanlib.ZModInt.zmodarith_auto_zmod_natcast_eq_zero_iff_even
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natCast_eq_zero_iff_even"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodarith_auto_zmod_natcast_eq_zero_iff_even
  unless ax.isEmpty do throwError "Axioms in ZMod.natCast_eq_zero_iff_even: {ax}"
  logInfo "exact zero-axiom: ZMod.natCast_eq_zero_iff_even"
  let s ← getConstInfo ``ZMod.intCast_eq_one_iff_odd
  let t ← getConstInfo ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_eq_one_iff_odd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_eq_one_iff_odd"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodarith_auto_zmod_intcast_eq_one_iff_odd
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_eq_one_iff_odd: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_eq_one_iff_odd"
  let s ← getConstInfo ``ZMod.natCast_eq_one_iff_odd
  let t ← getConstInfo ``Peanlib.ZModInt.zmodarith_auto_zmod_natcast_eq_one_iff_odd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natCast_eq_one_iff_odd"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodarith_auto_zmod_natcast_eq_one_iff_odd
  unless ax.isEmpty do throwError "Axioms in ZMod.natCast_eq_one_iff_odd: {ax}"
  logInfo "exact zero-axiom: ZMod.natCast_eq_one_iff_odd"
  let s ← getConstInfo ``ZMod.natCast_ne_zero_iff_odd
  let t ← getConstInfo ``Peanlib.ZModInt.zmodarith_auto_zmod_natcast_ne_zero_iff_odd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natCast_ne_zero_iff_odd"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodarith_auto_zmod_natcast_ne_zero_iff_odd
  unless ax.isEmpty do throwError "Axioms in ZMod.natCast_ne_zero_iff_odd: {ax}"
  logInfo "exact zero-axiom: ZMod.natCast_ne_zero_iff_odd"
