import NormUnitBridge
namespace Peanlib.QuadNormUnitRecoveredExact
open Peanlib.QuadNormUnitRecovered
theorem exactNormOne {d:Int}(hd:Int.le d 0)(z:Zsqrtd d) : qNR z=1↔qUnit z := Peanlib.QuadNormUnitRecovered.exactNormOne hd z
end Peanlib.QuadNormUnitRecoveredExact
#print axioms Peanlib.QuadNormUnitRecoveredExact.exactNormOne
