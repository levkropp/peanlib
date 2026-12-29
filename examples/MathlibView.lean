-- Build with the pinned Mathlib and the five names below.
-- The examples type-check the original notation. The audit names the
-- saved Peanlib theorems, whose types are checked by kernel conversion.
import AsMathlib

open Peanlib.AsMathlib

example (n : Nat) : Odd n ↔ n % 2 = 1 := nat_odd_iff n
example : Nat.Prime 2 := nat_prime_two
example (a b : Nat) : Nat.dist a b = Nat.dist b a := nat_dist_comm a b
example : Nat.totient 2 = 1 := nat_totient_two
-- The kernel-checked normalized spelling uses a separately defined recursive
-- function. The elaborator needs full transparency to recover this exact type.
example (n : Nat) : Nat.multichoose n 1 = n := by
  with_unfolding_all exact nat_multichoose_one_right n

#print axioms Peanlib.AsMathlib.nat_odd_iff
#print axioms Peanlib.AsMathlib.nat_prime_two
#print axioms Peanlib.AsMathlib.nat_dist_comm
#print axioms Peanlib.AsMathlib.nat_totient_two
#print axioms Peanlib.AsMathlib.nat_multichoose_one_right
