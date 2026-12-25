import ZModXgcdSupport
import Mathlib.Data.Int.Lemmas
import ZModXgcdReplay_458331cfd9516096
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zxgcd_auto_nat_gcd_eq_gcd_ab : ∀ (x y:Nat), Int.ofNat (Nat.gcd x y)=(x:Int)*Nat.gcdA x y+(y:Int)*Nat.gcdB x y := by
  exact intGcdBezoutCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_nat_xgcdaux_val : ∀ (x y:Nat), Nat.xgcdAux x 1 0 y 0 1=(Nat.gcd x y,Nat.xgcd x y) := by
  exact natXgcdInitialCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_nat_exists_mul_mod_eq_gcd : ∀ (k n:Nat), Nat.gcd n k<k→∃ m:Nat,m<k∧n*m%k=Nat.gcd n k := by
  exact natExistsMulModGcdCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_mul_inv_eq_gcd : ∀ (n:Nat) (a:ZMod n), zmul n a (zinv n a)=zcast n (Nat.gcd a.val n) := by
  exact zmulInvGcdCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_inv_one : ∀ (n:Nat), zinv n (zone n)=zone n := by
  exact zinvOneCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_isunit_iff_coprime : ∀ (m n:Nat), zunit n (zcast n m)↔Nat.gcd m n=1 := by
  intro m n
  exact zunitNatCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative n m

theorem zxgcd_auto_zmod_coprime_mod_iff_coprime : ∀ (m n:Nat), Nat.gcd (m%n) n=1↔Nat.gcd m n=1 := by
  exact zmodCoprimeModCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_isunit_prime_iff_not_dvd : ∀ (n p:Nat), znatPrime p→(zunit n (zcast n p)↔¬p∣n) := by
  exact zmodPrimeUnitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_isunit_prime_of_not_dvd : ∀ (n p:Nat), znatPrime p→(¬p∣n)→zunit n (zcast n p) := by
  intro n p hp
  exact (zmodPrimeUnitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative n p hp).mpr

theorem zxgcd_auto_zmod_prime_natcast_not_isunit_pow : ∀ (p d:Nat), znatPrime p→0<d→¬zunit (Nat.pow p d) (zcast (Nat.pow p d) p) := by
  exact zprimePowNonUnitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_coe_mul_inv_eq_one : ∀ (n x:Nat), Nat.gcd x n=1→zmul n (zcast n x) (zinv n (zcast n x))=zone n := by
  exact zmodNatMulInvCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_mul_val_inv : ∀ (m n:Nat), Nat.gcd m n=1→zmul n (zcast n m) (zcast n (zinv n (zcast n m)).val)=zone n := by
  exact zmodNatMulValInvCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_val_inv_mul : ∀ (m n:Nat), Nat.gcd m n=1→zmul n (zcast n (zinv n (zcast n m)).val) (zcast n m)=zone n := by
  exact zmodValInvMulCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_coe_unitofcoprime : ∀ (n x:Nat) (h:Nat.gcd x n=1), (zunitOfNatCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative n x h).val=zcast n x := by
  exact zcoeUnitNatCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_val_coe_unit_coprime : ∀ (n:Nat) (u:zunits n), Nat.gcd u.val.val n=1 := by
  exact zvalUnitCoprimeCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_inv_coe_unit : ∀ (n:Nat) (u:zunits n), zinv n u.val=u.inv := by
  exact zinvUnitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_mul_inv_of_unit : ∀ (n:Nat) (a:ZMod n), zunit n a→zmul n a (zinv n a)=zone n := by
  exact zmulInvUnitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_inv_mul_of_unit : ∀ (n:Nat) (a:ZMod n), zunit n a→zmul n (zinv n a) a=zone n := by
  exact zinvMulUnitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_inv_eq_of_mul_eq_one : ∀ (n:Nat) (a b:ZMod n), zmul n a b=zone n→zinv n a=b := by
  exact zinvEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_inv_neg_one : ∀ (n:Nat), zinv n (zneg n (zone n))=zneg n (zone n) := by
  exact zinvNegOneCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_inv_mul_eq_one_of_isunit : ∀ (n:Nat) (a:ZMod n), zunit n a→∀ (b:ZMod n), zmul n (zinv n a) b=zone n↔a=b := by
  intro n a ha b
  exact zinvMulEqOneIffCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative n a b ha

theorem zxgcd_auto_zmod_isunit_inv : ∀ (n:Nat) (a:Int), zunit n (zint n a)→zunit n (zinv n (zint n a)) := by
  exact zinvIsUnitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_coe_int_mul_inv_eq_one : ∀ (n:Nat) (a:Int), icoprimeX a (n:Int)→zmul n (zint n a) (zinv n (zint n a))=zone n := by
  exact zmodIntMulInvCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_coe_int_inv_mul_eq_one : ∀ (n:Nat) (a:Int), icoprimeX a (n:Int)→zmul n (zinv n (zint n a)) (zint n a)=zone n := by
  exact zmodIntInvMulCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative

theorem zxgcd_auto_zmod_coe_int_mul_val_inv : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (a:Int), icoprimeX a (n:Int)→zmul n (zint n a) (zcast n (zinv n (zint n a)).val)=zone n := by
  intro n h a
  exact zmodIntMulValInvCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) a

theorem zxgcd_auto_zmod_coe_int_val_inv_mul : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (a:Int), icoprimeX a (n:Int)→zmul n (zcast n (zinv n (zint n a)).val) (zint n a)=zone n := by
  intro n h a
  exact zmodIntValInvMulCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) a

theorem zxgcd_auto_zmod_coe_unitofiscoprime : ∀ (n:Nat) (a:Int) (h:icoprimeX a (n:Int)), (zunitOfIntCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative n a h).val=zint n a := by
  exact zcoeUnitIntCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Nat.gcd_eq_gcd_ab
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_nat_gcd_eq_gcd_ab
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.gcd_eq_gcd_ab"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_nat_gcd_eq_gcd_ab
  unless ax.isEmpty do throwError "Axioms in Nat.gcd_eq_gcd_ab: {ax}"
  logInfo "exact zero-axiom: Nat.gcd_eq_gcd_ab"
  let s ← getConstInfo ``Nat.xgcdAux_val
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_nat_xgcdaux_val
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.xgcdAux_val"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_nat_xgcdaux_val
  unless ax.isEmpty do throwError "Axioms in Nat.xgcdAux_val: {ax}"
  logInfo "exact zero-axiom: Nat.xgcdAux_val"
  let s ← getConstInfo ``Nat.exists_mul_mod_eq_gcd
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_nat_exists_mul_mod_eq_gcd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.exists_mul_mod_eq_gcd"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_nat_exists_mul_mod_eq_gcd
  unless ax.isEmpty do throwError "Axioms in Nat.exists_mul_mod_eq_gcd: {ax}"
  logInfo "exact zero-axiom: Nat.exists_mul_mod_eq_gcd"
  let s ← getConstInfo ``ZMod.mul_inv_eq_gcd
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_mul_inv_eq_gcd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.mul_inv_eq_gcd"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_mul_inv_eq_gcd
  unless ax.isEmpty do throwError "Axioms in ZMod.mul_inv_eq_gcd: {ax}"
  logInfo "exact zero-axiom: ZMod.mul_inv_eq_gcd"
  let s ← getConstInfo ``ZMod.inv_one
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.inv_one"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_one
  unless ax.isEmpty do throwError "Axioms in ZMod.inv_one: {ax}"
  logInfo "exact zero-axiom: ZMod.inv_one"
  let s ← getConstInfo ``ZMod.isUnit_iff_coprime
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_isunit_iff_coprime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.isUnit_iff_coprime"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_isunit_iff_coprime
  unless ax.isEmpty do throwError "Axioms in ZMod.isUnit_iff_coprime: {ax}"
  logInfo "exact zero-axiom: ZMod.isUnit_iff_coprime"
  let s ← getConstInfo ``ZMod.coprime_mod_iff_coprime
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_coprime_mod_iff_coprime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.coprime_mod_iff_coprime"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_coprime_mod_iff_coprime
  unless ax.isEmpty do throwError "Axioms in ZMod.coprime_mod_iff_coprime: {ax}"
  logInfo "exact zero-axiom: ZMod.coprime_mod_iff_coprime"
  let s ← getConstInfo ``ZMod.isUnit_prime_iff_not_dvd
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_isunit_prime_iff_not_dvd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.isUnit_prime_iff_not_dvd"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_isunit_prime_iff_not_dvd
  unless ax.isEmpty do throwError "Axioms in ZMod.isUnit_prime_iff_not_dvd: {ax}"
  logInfo "exact zero-axiom: ZMod.isUnit_prime_iff_not_dvd"
  let s ← getConstInfo ``ZMod.isUnit_prime_of_not_dvd
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_isunit_prime_of_not_dvd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.isUnit_prime_of_not_dvd"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_isunit_prime_of_not_dvd
  unless ax.isEmpty do throwError "Axioms in ZMod.isUnit_prime_of_not_dvd: {ax}"
  logInfo "exact zero-axiom: ZMod.isUnit_prime_of_not_dvd"
  let s ← getConstInfo ``ZMod.prime_natCast_not_isUnit_pow
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_prime_natcast_not_isunit_pow
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.prime_natCast_not_isUnit_pow"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_prime_natcast_not_isunit_pow
  unless ax.isEmpty do throwError "Axioms in ZMod.prime_natCast_not_isUnit_pow: {ax}"
  logInfo "exact zero-axiom: ZMod.prime_natCast_not_isUnit_pow"
  let s ← getConstInfo ``ZMod.coe_mul_inv_eq_one
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_mul_inv_eq_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.coe_mul_inv_eq_one"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_mul_inv_eq_one
  unless ax.isEmpty do throwError "Axioms in ZMod.coe_mul_inv_eq_one: {ax}"
  logInfo "exact zero-axiom: ZMod.coe_mul_inv_eq_one"
  let s ← getConstInfo ``ZMod.mul_val_inv
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_mul_val_inv
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.mul_val_inv"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_mul_val_inv
  unless ax.isEmpty do throwError "Axioms in ZMod.mul_val_inv: {ax}"
  logInfo "exact zero-axiom: ZMod.mul_val_inv"
  let s ← getConstInfo ``ZMod.val_inv_mul
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_val_inv_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_inv_mul"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_val_inv_mul
  unless ax.isEmpty do throwError "Axioms in ZMod.val_inv_mul: {ax}"
  logInfo "exact zero-axiom: ZMod.val_inv_mul"
  let s ← getConstInfo ``ZMod.coe_unitOfCoprime
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_unitofcoprime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.coe_unitOfCoprime"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_unitofcoprime
  unless ax.isEmpty do throwError "Axioms in ZMod.coe_unitOfCoprime: {ax}"
  logInfo "exact zero-axiom: ZMod.coe_unitOfCoprime"
  let s ← getConstInfo ``ZMod.val_coe_unit_coprime
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_val_coe_unit_coprime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_coe_unit_coprime"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_val_coe_unit_coprime
  unless ax.isEmpty do throwError "Axioms in ZMod.val_coe_unit_coprime: {ax}"
  logInfo "exact zero-axiom: ZMod.val_coe_unit_coprime"
  let s ← getConstInfo ``ZMod.inv_coe_unit
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_coe_unit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.inv_coe_unit"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_coe_unit
  unless ax.isEmpty do throwError "Axioms in ZMod.inv_coe_unit: {ax}"
  logInfo "exact zero-axiom: ZMod.inv_coe_unit"
  let s ← getConstInfo ``ZMod.mul_inv_of_unit
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_mul_inv_of_unit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.mul_inv_of_unit"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_mul_inv_of_unit
  unless ax.isEmpty do throwError "Axioms in ZMod.mul_inv_of_unit: {ax}"
  logInfo "exact zero-axiom: ZMod.mul_inv_of_unit"
  let s ← getConstInfo ``ZMod.inv_mul_of_unit
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_mul_of_unit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.inv_mul_of_unit"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_mul_of_unit
  unless ax.isEmpty do throwError "Axioms in ZMod.inv_mul_of_unit: {ax}"
  logInfo "exact zero-axiom: ZMod.inv_mul_of_unit"
  let s ← getConstInfo ``ZMod.inv_eq_of_mul_eq_one
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_eq_of_mul_eq_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.inv_eq_of_mul_eq_one"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_eq_of_mul_eq_one
  unless ax.isEmpty do throwError "Axioms in ZMod.inv_eq_of_mul_eq_one: {ax}"
  logInfo "exact zero-axiom: ZMod.inv_eq_of_mul_eq_one"
  let s ← getConstInfo ``ZMod.inv_neg_one
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_neg_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.inv_neg_one"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_neg_one
  unless ax.isEmpty do throwError "Axioms in ZMod.inv_neg_one: {ax}"
  logInfo "exact zero-axiom: ZMod.inv_neg_one"
  let s ← getConstInfo ``ZMod.inv_mul_eq_one_of_isUnit
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_mul_eq_one_of_isunit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.inv_mul_eq_one_of_isUnit"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_mul_eq_one_of_isunit
  unless ax.isEmpty do throwError "Axioms in ZMod.inv_mul_eq_one_of_isUnit: {ax}"
  logInfo "exact zero-axiom: ZMod.inv_mul_eq_one_of_isUnit"
  let s ← getConstInfo ``ZMod.isUnit_inv
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_isunit_inv
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.isUnit_inv"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_isunit_inv
  unless ax.isEmpty do throwError "Axioms in ZMod.isUnit_inv: {ax}"
  logInfo "exact zero-axiom: ZMod.isUnit_inv"
  let s ← getConstInfo ``ZMod.coe_int_mul_inv_eq_one
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_int_mul_inv_eq_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.coe_int_mul_inv_eq_one"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_int_mul_inv_eq_one
  unless ax.isEmpty do throwError "Axioms in ZMod.coe_int_mul_inv_eq_one: {ax}"
  logInfo "exact zero-axiom: ZMod.coe_int_mul_inv_eq_one"
  let s ← getConstInfo ``ZMod.coe_int_inv_mul_eq_one
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_int_inv_mul_eq_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.coe_int_inv_mul_eq_one"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_int_inv_mul_eq_one
  unless ax.isEmpty do throwError "Axioms in ZMod.coe_int_inv_mul_eq_one: {ax}"
  logInfo "exact zero-axiom: ZMod.coe_int_inv_mul_eq_one"
  let s ← getConstInfo ``ZMod.coe_int_mul_val_inv
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_int_mul_val_inv
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.coe_int_mul_val_inv"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_int_mul_val_inv
  unless ax.isEmpty do throwError "Axioms in ZMod.coe_int_mul_val_inv: {ax}"
  logInfo "exact zero-axiom: ZMod.coe_int_mul_val_inv"
  let s ← getConstInfo ``ZMod.coe_int_val_inv_mul
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_int_val_inv_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.coe_int_val_inv_mul"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_int_val_inv_mul
  unless ax.isEmpty do throwError "Axioms in ZMod.coe_int_val_inv_mul: {ax}"
  logInfo "exact zero-axiom: ZMod.coe_int_val_inv_mul"
  let s ← getConstInfo ``ZMod.coe_unitOfIsCoprime
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_unitofiscoprime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.coe_unitOfIsCoprime"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_unitofiscoprime
  unless ax.isEmpty do throwError "Axioms in ZMod.coe_unitOfIsCoprime: {ax}"
  logInfo "exact zero-axiom: ZMod.coe_unitOfIsCoprime"
