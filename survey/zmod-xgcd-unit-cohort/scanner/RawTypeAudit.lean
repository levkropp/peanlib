import ZModXgcdSupport
import Mathlib.Data.ZMod.Units
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Nat.gcd_eq_gcd_ab,`Nat.xgcdAux_val,`Nat.exists_mul_mod_eq_gcd,`ZMod.inv_zero,`ZMod.mul_inv_eq_gcd,`ZMod.inv_one,`ZMod.isUnit_iff_coprime,`ZMod.coprime_mod_iff_coprime,`ZMod.isUnit_prime_iff_not_dvd,`ZMod.isUnit_prime_of_not_dvd,`ZMod.prime_natCast_not_isUnit_pow,`ZMod.coe_mul_inv_eq_one,`ZMod.mul_val_inv,`ZMod.val_inv_mul,`ZMod.coe_unitOfCoprime,`ZMod.val_coe_unit_coprime,`ZMod.inv_coe_unit,`ZMod.mul_inv_of_unit,`ZMod.inv_mul_of_unit,`ZMod.inv_eq_of_mul_eq_one,`ZMod.inv_neg_one,`ZMod.inv_mul_eq_one_of_isUnit,`ZMod.isUnit_inv,`ZMod.coe_int_mul_inv_eq_one,`ZMod.coe_int_inv_mul_eq_one,`ZMod.coe_int_mul_val_inv,`ZMod.coe_int_val_inv_mul,`ZMod.coe_unitOfIsCoprime,`ZMod.coe_int_isUnit_iff_isCoprime] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
