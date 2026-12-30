import MinMaxDraft
namespace Peanlib.CloudMinMax.Boundary
open Peanlib.CloudMinMax
variable {α:Type} [LinearOrder α]
local instance (priority := 3000) suppliedPartial : PartialOrder α := @LinearOrder.toPartialOrder α ‹LinearOrder α›
local instance (priority := 3000) suppliedPreorder : Preorder α := @PartialOrder.toPreorder α suppliedPartial
local instance (priority := 3000) suppliedLE : LE α := @Preorder.toLE α suppliedPreorder
local instance (priority := 3000) suppliedLT : LT α := @Preorder.toLT α suppliedPreorder
local instance (priority := 3000) suppliedMin : Min α := @LinearOrder.toMin α ‹LinearOrder α›
local instance (priority := 3000) suppliedMax : Max α := @LinearOrder.toMax α ‹LinearOrder α›
theorem equalMinMax (a:α) : min a a=a∧max a a=a := ⟨minLeftIff.mpr le_rfl,maxLeftIff.mpr le_rfl⟩
theorem equalNoStrict (a:α) : ¬min a a<max a a := fun h=>minMaxStrict.mp h rfl
theorem forwardChoice {a b:α} (h:a<b) : min a b=a∧max a b=b := ⟨minLeftIff.mpr h.le,maxRightIff.mpr h.le⟩
theorem reverseChoice {a b:α} (h:b<a) : min a b=b∧max a b=a := ⟨minRightIff.mpr h.le,maxLeftIff.mpr h.le⟩
end Peanlib.CloudMinMax.Boundary
#print axioms Peanlib.CloudMinMax.Boundary.equalMinMax
#print axioms Peanlib.CloudMinMax.Boundary.equalNoStrict
#print axioms Peanlib.CloudMinMax.Boundary.forwardChoice
#print axioms Peanlib.CloudMinMax.Boundary.reverseChoice
