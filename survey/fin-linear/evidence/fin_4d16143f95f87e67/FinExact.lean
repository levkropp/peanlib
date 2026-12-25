import Arithmetic
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fin.Fin2
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.SuccPredOrder
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.NumberTheory.ArithmeticFunction.Misc
namespace Peanlib.FinLinear
set_option maxHeartbeats 8000000
theorem exact_1 : type_of% @Nat.stirlingFirst_zero_succ := by
  intro x0
  exact Replay.arithmetic 

theorem exact_2 : type_of% @Nat.stirlingFirst_succ_zero := by
  intro x0
  exact Replay.arithmetic 

theorem exact_3 : type_of% @Nat.stirlingSecond_zero_succ := by
  intro x0
  exact Replay.arithmetic 

theorem exact_4 : type_of% @Nat.stirlingSecond_succ_zero := by
  intro x0
  exact Replay.arithmetic 

end Peanlib.FinLinear
#print axioms Peanlib.FinLinear.exact_1
#print axioms Peanlib.FinLinear.exact_2
#print axioms Peanlib.FinLinear.exact_3
#print axioms Peanlib.FinLinear.exact_4
