import AssociatedSupport
namespace Peanlib.QuadNormAssociatedRecoveredExact
open Peanlib.QuadNormAssociatedRecovered Peanlib.QuadNormUnitRecovered
theorem exactAssociated {d:Int}(hd:Int.le d 0){x y:Zsqrtd d}(h:qAssoc x y) : qNR x=qNR y := Peanlib.QuadNormAssociatedRecovered.exactAssociated hd h
end Peanlib.QuadNormAssociatedRecoveredExact
#print axioms Peanlib.QuadNormAssociatedRecoveredExact.exactAssociated
