import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_4c8e947e154e : type_of% @Fin.one_eq_mk_of_lt := by
  intro n h
  have certificate := Replay.arithmetic n 1 (1%n) h (Peanlib.SubgraphSupport.modGraph 1 n)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_4c8e947e154e
