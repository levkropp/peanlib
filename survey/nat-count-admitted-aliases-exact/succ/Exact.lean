import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import Mathlib.Data.Nat.Count
namespace Peanlib.NatCountAliasExact
set_option maxHeartbeats 10000000
theorem succTrue : type_of% @Nat.count_succ_eq_succ_count := by
  intro p inst n h
  exact (Peanlib.NatCountPA.succEqIff Replay.exportedNegative p n).mpr h
theorem succFalse : type_of% @Nat.count_succ_eq_count := by
  intro p inst n h
  exact (Peanlib.NatCountPA.succZeroIff Replay.exportedNegative p n).mpr h
end Peanlib.NatCountAliasExact
#print axioms Peanlib.NatCountAliasExact.succTrue
#print axioms Peanlib.NatCountAliasExact.succFalse
