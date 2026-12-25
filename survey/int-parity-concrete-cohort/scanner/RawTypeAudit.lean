import IntParitySupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.even_iff,`Int.not_even_iff,`Int.not_even_one,`Int.even_add,`Int.two_not_dvd_two_mul_add_one,`Int.even_sub,`Int.even_add_one,`Int.even_sub_one,`Int.even_mul,`Int.even_pow,`Int.even_pow',`Int.even_coe_nat,`Int.two_mul_ediv_two_of_even,`Int.ediv_two_mul_two_of_even,`Int.isSquare_sign_iff,`Int.odd_iff,`Int.not_odd_iff,`Int.not_odd_zero,`Int.not_odd_iff_even,`Int.not_even_iff_odd,`Int.even_or_odd,`Int.even_or_odd',`Int.even_xor_odd,`Int.even_xor_odd',`Int.even_add',`Int.not_even_two_mul_add_one,`Int.even_sub',`Int.odd_mul,`Int.Odd.of_mul_left,`Int.Odd.of_mul_right,`Int.odd_pow,`Int.odd_pow',`Int.odd_add,`Int.odd_add',`Int.ne_of_odd_add,`Int.odd_sub,`Int.odd_sub',`Int.even_mul_succ_self,`Int.even_mul_pred_self,`Int.odd_coe_nat,`Int.natAbs_even,`Int.natAbs_odd,`Int.two_dvd_mul_add_one,`Int.two_mul_ediv_two_add_one_of_odd,`Int.ediv_two_mul_two_add_one_of_odd,`Int.add_one_ediv_two_mul_two_of_odd,`Int.two_mul_ediv_two_of_odd,`Int.even_sign_iff,`Int.odd_sign_iff,`Int.isSquare_natCast_iff,`Int.isSquare_ofNat_iff,`Int.natCast_pow_pred,`Int.coe_nat_two_pow_pred,`Int.four_dvd_add_or_sub_of_odd] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
