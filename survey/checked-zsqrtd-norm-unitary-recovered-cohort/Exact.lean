import UnitarySupport
namespace Peanlib.QuadNormUnitaryRecoveredExact
open Peanlib.QuadNormUnitaryRecovered
theorem exactUnitary {d:Int}{a:Zsqrtd d} : qNR a=1↔qUnitary a := Peanlib.QuadNormUnitaryRecovered.exactUnitary a
end Peanlib.QuadNormUnitaryRecoveredExact
#print axioms Peanlib.QuadNormUnitaryRecoveredExact.exactUnitary
