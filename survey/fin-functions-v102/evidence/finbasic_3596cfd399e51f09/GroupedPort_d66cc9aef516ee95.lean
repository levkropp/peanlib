import Replay
import FinTableBase
import FinTableSupport
import ModListScalar
import NatModList
import FinTupleRepeat
import FinBasicExact
import FinBasicRelations
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_31677b7b0c2b : type_of% @Fin.strong_induction_on := by
  intro n P h i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicRelations.strongInd certificate h i

theorem exact_5f62fdf91eaa : type_of% @Fin.liftFun_iff_succ := by
  intro n α r inst f
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicRelations.liftSucc certificate r f
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_31677b7b0c2b
#print axioms Peanlib.FinFunctionExact.exact_5f62fdf91eaa
