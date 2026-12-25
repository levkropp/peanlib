import ZModIntSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.ZModBridge
theorem zmodint_auto_zmod_intcast_eq_intcast_iff : ∀ (a b:Int) (c:Nat), zint c a=zint c b ↔ Int.ModEq (c:Int) a b := by
  intro a b c
  exact signedCastEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative c a b

theorem zmodint_auto_zmod_intcast_eq_intcast_iff_prime : ∀ (a b:Int) (c:Nat), zint c a=zint c b ↔ a%(c:Int)=b%(c:Int) := by
  intro a b c
  exact signedCastEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative c a b

theorem zmodint_auto_zmod_val_intcast : ∀ (n:Nat) (a:Int) [h : @NeZero Nat ⟨0⟩ n], Int.ofNat (zint n a).val=a%(n:Int) := by
  intro n a h
  exact signedCastValCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) a

theorem zmodint_auto_zmod_intcast_zmod_eq_zero_iff_dvd : ∀ (a:Int) (b:Nat), zint b a=zzero b ↔ (b:Int)∣a := by
  intro a b
  exact signedCastDvdCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative b a

theorem zmodint_auto_zmod_coe_intcast : ∀ (n:Nat) (a:Int), zout n (zint n a)=a%(n:Int) := by
  exact signedCastOutCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmodint_auto_zmod_intcast_zmod_cast : ∀ (n:Nat) (a:ZMod n), zint n (zout n a)=a := by
  exact castRightInverseCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmodint_auto_zmod_intcast_rightinverse : ∀ (n:Nat), Function.RightInverse (zout n) (zint n) := by
  exact castRightInverseCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmodint_auto_zmod_intcast_surjective : ∀ (n:Nat), Function.Surjective (zint n) := by
  intro n a
  exact ⟨zout n a,castRightInverseCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n a⟩

theorem zmodint_auto_zmod_intcast_eq_iff : ∀ (p:Nat) (n:Int) (z:ZMod p) [h : @NeZero Nat ⟨0⟩ p], zint p n=z ↔ ∃ k:Int,n=Int.ofNat z.val+(p:Int)*k := by
  intro p n z h
  exact signedCastEqDecompCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative p (@NeZero.ne Nat ⟨0⟩ p h) n z

theorem zmodint_auto_zmod_intcast_mod : ∀ (a:Int) (b:Nat), zint b (a%(b:Int))=zint b a := by
  intro a b
  exact signedCastModCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative b a

theorem zmodint_auto_zmod_natcast_eq_natcast_iff : ∀ (a b c:Nat), zcast c a=zcast c b ↔ Nat.ModEq c a b := by
  intro a b c
  exact natCastEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative c a b

theorem zmodint_auto_zmod_natcast_eq_natcast_iff_prime : ∀ (a b c:Nat), zcast c a=zcast c b ↔ a%c=b%c := by
  intro a b c
  exact natCastEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative c a b
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.intCast_eq_intCast_iff
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_eq_intcast_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_eq_intCast_iff"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_eq_intcast_iff
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_eq_intCast_iff: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_eq_intCast_iff"
  let s ← getConstInfo ``ZMod.intCast_eq_intCast_iff'
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_eq_intcast_iff_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_eq_intCast_iff'"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_eq_intcast_iff_prime
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_eq_intCast_iff': {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_eq_intCast_iff'"
  let s ← getConstInfo ``ZMod.val_intCast
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_val_intcast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_intCast"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_val_intcast
  unless ax.isEmpty do throwError "Axioms in ZMod.val_intCast: {ax}"
  logInfo "exact zero-axiom: ZMod.val_intCast"
  let s ← getConstInfo ``ZMod.intCast_zmod_eq_zero_iff_dvd
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_zmod_eq_zero_iff_dvd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_zmod_eq_zero_iff_dvd"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_zmod_eq_zero_iff_dvd
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_zmod_eq_zero_iff_dvd: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_zmod_eq_zero_iff_dvd"
  let s ← getConstInfo ``ZMod.coe_intCast
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_coe_intcast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.coe_intCast"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_coe_intcast
  unless ax.isEmpty do throwError "Axioms in ZMod.coe_intCast: {ax}"
  logInfo "exact zero-axiom: ZMod.coe_intCast"
  let s ← getConstInfo ``ZMod.intCast_zmod_cast
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_zmod_cast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_zmod_cast"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_zmod_cast
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_zmod_cast: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_zmod_cast"
  let s ← getConstInfo ``ZMod.intCast_rightInverse
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_rightinverse
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_rightInverse"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_rightinverse
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_rightInverse: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_rightInverse"
  let s ← getConstInfo ``ZMod.intCast_surjective
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_surjective
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_surjective"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_surjective
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_surjective: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_surjective"
  let s ← getConstInfo ``ZMod.intCast_eq_iff
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_eq_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_eq_iff"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_eq_iff
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_eq_iff: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_eq_iff"
  let s ← getConstInfo ``ZMod.intCast_mod
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_mod
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.intCast_mod"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_intcast_mod
  unless ax.isEmpty do throwError "Axioms in ZMod.intCast_mod: {ax}"
  logInfo "exact zero-axiom: ZMod.intCast_mod"
  let s ← getConstInfo ``ZMod.natCast_eq_natCast_iff
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_natcast_eq_natcast_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natCast_eq_natCast_iff"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_natcast_eq_natcast_iff
  unless ax.isEmpty do throwError "Axioms in ZMod.natCast_eq_natCast_iff: {ax}"
  logInfo "exact zero-axiom: ZMod.natCast_eq_natCast_iff"
  let s ← getConstInfo ``ZMod.natCast_eq_natCast_iff'
  let t ← getConstInfo ``Peanlib.ZModInt.zmodint_auto_zmod_natcast_eq_natcast_iff_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natCast_eq_natCast_iff'"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmodint_auto_zmod_natcast_eq_natcast_iff_prime
  unless ax.isEmpty do throwError "Axioms in ZMod.natCast_eq_natCast_iff': {ax}"
  logInfo "exact zero-axiom: ZMod.natCast_eq_natCast_iff'"
