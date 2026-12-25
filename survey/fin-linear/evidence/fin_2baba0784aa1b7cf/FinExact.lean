import Arithmetic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.PNat.Defs
import Mathlib.Data.Stream.Init
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Encodable.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinLinear
set_option maxHeartbeats 8000000
theorem exact_1 : type_of% @untopD_coe_enat := by
  intro x0 x1
  exact Replay.arithmetic x1

theorem exact_3 : type_of% @ENat.toNat_natCast := by
  intro x0
  exact Replay.arithmetic x0

theorem exact_4 : type_of% @Nat.cast_id := by
  intro x0
  exact Replay.arithmetic x0

theorem exact_8 : type_of% @Nat.natPred_succPNat := by
  intro x0
  exact Replay.arithmetic x0

theorem exact_9 : type_of% @Stream'.get_nats := by
  intro x0
  exact Replay.arithmetic x0

theorem exact_11 : type_of% @Encodable.encode_nat := by
  intro x0
  exact Replay.arithmetic x0

end Peanlib.FinLinear
#print axioms Peanlib.FinLinear.exact_1
#print axioms Peanlib.FinLinear.exact_3
#print axioms Peanlib.FinLinear.exact_4
#print axioms Peanlib.FinLinear.exact_8
#print axioms Peanlib.FinLinear.exact_9
#print axioms Peanlib.FinLinear.exact_11
