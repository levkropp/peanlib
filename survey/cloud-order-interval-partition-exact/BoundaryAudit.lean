import IntervalPartitionDraft
namespace Peanlib.CloudIntervalPartition.Boundary
variable {α:Type} [LinearOrder α] {a b c:α}
local instance (priority := 3000) suppliedPartial : PartialOrder α := @LinearOrder.toPartialOrder α ‹LinearOrder α›
local instance (priority := 3000) suppliedPreorder : Preorder α := @PartialOrder.toPreorder α suppliedPartial
local instance (priority := 3000) suppliedLE : LE α := @Preorder.toLE α suppliedPreorder
local instance (priority := 3000) suppliedLT : LT α := @Preorder.toLT α suppliedPreorder
theorem cutInRight (_ha:a≤b) (hc:b≤c) : ¬(a≤b∧b<b) ∧ (b≤b∧b≤c) :=
  ⟨fun h=>lt_irrefl _ h.2,⟨le_rfl,hc⟩⟩
theorem cutInLeft (ha:a≤b) (_hc:b<c) : (a≤b∧b≤b) ∧ ¬(b<b∧b<c) :=
  ⟨⟨ha,le_rfl⟩,fun h=>lt_irrefl _ h.1⟩
theorem cutInBoth (ha:a≤b) (hc:b≤c) : (a≤b∧b≤b) ∧ (b≤b∧b≤c) :=
  ⟨⟨ha,le_rfl⟩,⟨le_rfl,hc⟩⟩
theorem emptyStrictOuter (x:α) : ¬(a<x∧x<a) := fun h=>lt_irrefl _ (lt_trans h.1 h.2)
end Peanlib.CloudIntervalPartition.Boundary
#print axioms Peanlib.CloudIntervalPartition.Boundary.cutInRight
#print axioms Peanlib.CloudIntervalPartition.Boundary.cutInLeft
#print axioms Peanlib.CloudIntervalPartition.Boundary.cutInBoth
#print axioms Peanlib.CloudIntervalPartition.Boundary.emptyStrictOuter
