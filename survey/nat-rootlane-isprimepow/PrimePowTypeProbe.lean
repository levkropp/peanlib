import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Factorization.PrimePow
import Lean.Util.CollectAxioms
open Lean
#print axioms IsPrimePow
#print axioms Prime
#print axioms Nat.Prime
run_cmd do
 let env ← getEnv
 for name in [`Nat.Prime.isPrimePow,`isPrimePow_nat_iff,`isPrimePow_nat_iff_bounded,`isPrimePow_nat_iff_bounded_log,`isPrimePow_nat_iff_bounded_log_minFac,`IsPrimePow.two_le,`IsPrimePow.pos,`IsPrimePow.one_lt,`IsPrimePow.dvd,`isPrimePow_iff_unique_prime_dvd,`isPrimePow_pow_iff,`Nat.Coprime.isPrimePow_dvd_mul,`IsPrimePow.minFac_pow_factorization_eq,`isPrimePow_of_minFac_pow_factorization_eq,`isPrimePow_iff_minFac_pow_factorization_eq] do
   let some c := env.find? name | continue
   let mut deps : List Name := []
   for d in c.type.getUsedConstants do
     for a in ← collectAxioms d do
       unless deps.contains a do deps := deps ++ [a]
   IO.println s!"{name}: {deps}"
