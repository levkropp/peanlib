import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import Mathlib.Data.Nat.Count
namespace Peanlib.NatCountAliasExact
set_option maxHeartbeats 10000000
theorem countFull : type_of% @Nat.count_of_forall := by
  intro p inst n h
  exact (Peanlib.NatCountExtra.full Replay.exportedNegative p n).mpr h
theorem countEmpty : type_of% @Nat.count_of_forall_not := by
  intro p inst n h
  exact (Peanlib.NatCountExtra.empty Replay.exportedNegative p n).mpr h
end Peanlib.NatCountAliasExact
#print axioms Peanlib.NatCountAliasExact.countFull
#print axioms Peanlib.NatCountAliasExact.countEmpty
