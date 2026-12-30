import MinMaxDraft
namespace Peanlib.CloudMinMaxLaws
open Peanlib.CloudMinMax
universe u
variable {α:Type u} [l:LinearOrder α]
local instance (priority:=3000) suppliedPartial : PartialOrder α := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder α := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE α := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedMin : Min α := l.toMin
local instance (priority:=3000) suppliedMax : Max α := l.toMax
set_option maxHeartbeats 0
private theorem minLL (a b:α) : min a b≤a := fromMinLeft le_rfl
private theorem minLR (a b:α) : min a b≤b := fromMinRight le_rfl
private theorem maxLL (a b:α) : a≤max a b := fromMaxLeft le_rfl
private theorem maxLR (a b:α) : b≤max a b := fromMaxRight le_rfl

theorem lawfulInf : Std.LawfulOrderInf α := ⟨fun a b c=>lowMin (a:=b) (b:=c) (c:=a)⟩
theorem lawfulSup : Std.LawfulOrderSup α := ⟨fun a b c=>highMax (a:=a) (b:=b) (c:=c)⟩
theorem minIdem : Std.IdempotentOp (α:=α) min :=
  ⟨fun a=>le_antisymm (minLL a a) (lowMin.mpr ⟨le_rfl,le_rfl⟩)⟩
theorem maxIdem : Std.IdempotentOp (α:=α) max :=
  ⟨fun a=>le_antisymm (highMax.mpr ⟨le_rfl,le_rfl⟩) (maxLL a a)⟩
theorem minComm : Std.Commutative (α:=α) min := by
  constructor
  intro a b
  exact le_antisymm (lowMin.mpr ⟨minLR a b,minLL a b⟩) (lowMin.mpr ⟨minLR b a,minLL b a⟩)
theorem maxComm : Std.Commutative (α:=α) max := by
  constructor
  intro a b
  exact le_antisymm (highMax.mpr ⟨maxLR b a,maxLL b a⟩) (highMax.mpr ⟨maxLR a b,maxLL a b⟩)
theorem minAssoc : Std.Associative (α:=α) min := by
  constructor
  intro a b c
  apply le_antisymm
  · exact lowMin.mpr ⟨le_trans (minLL (min a b) c) (minLL a b),
      lowMin.mpr ⟨le_trans (minLL (min a b) c) (minLR a b),minLR (min a b) c⟩⟩
  · exact lowMin.mpr ⟨lowMin.mpr ⟨minLL a (min b c),le_trans (minLR a (min b c)) (minLL b c)⟩,
      le_trans (minLR a (min b c)) (minLR b c)⟩
theorem maxAssoc : Std.Associative (α:=α) max := by
  constructor
  intro a b c
  apply le_antisymm
  · exact highMax.mpr ⟨highMax.mpr ⟨maxLL a (max b c),le_trans (maxLL b c) (maxLR a (max b c))⟩,
      le_trans (maxLR b c) (maxLR a (max b c))⟩
  · exact highMax.mpr ⟨le_trans (maxLL a b) (maxLL (max a b) c),
      highMax.mpr ⟨le_trans (maxLR a b) (maxLL (max a b) c),maxLR (max a b) c⟩⟩
end Peanlib.CloudMinMaxLaws
