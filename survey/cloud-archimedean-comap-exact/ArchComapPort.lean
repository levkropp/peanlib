import WordPort
import Mathlib.Algebra.Order.Archimedean.Basic
namespace Peanlib.CloudArchComap
open Peanlib.CloudNatCastMapPrime
universe u v
variable {G:Type u} {M:Type v}
@[to_additive mapNsmul]
private theorem mapPow [Monoid G] [Monoid M] (f:G→*M) (a:G) (n:Nat) : f (a^n)=(f a)^n := by
  refine propagate (fun n=>f (a^n)=(f a)^n) ?_ ?_ n
  · rw [pow_zero,pow_zero,map_one]
  · intro k ih;rw [pow_succ,pow_succ,map_mul,ih]

section
variable [g:CommMonoid G] [og:LinearOrder G] [m:CommMonoid M] [om:PartialOrder M]
local instance (priority:=4000) cleanGM : Monoid G := g.toMonoid
local instance (priority:=4000) cleanMM : Monoid M := m.toMonoid
local instance (priority:=4000) cleanPG : PartialOrder G := og.toPartialOrder
local instance (priority:=4000) cleanPreG : Preorder G := og.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLG : LE G := og.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanTG : LT G := og.toPartialOrder.toPreorder.toLT
local instance (priority:=4000) cleanPreM : Preorder M := om.toPreorder
local instance (priority:=4000) cleanLM : LE M := om.toPreorder.toLE
local instance (priority:=4000) cleanTM : LT M := om.toPreorder.toLT
variable [MulArchimedean M]
theorem mulComap (f:G→*M) (hf:StrictMono f) : MulArchimedean G := ⟨by
  intro x y hy
  have h := hf hy
  rw [map_one] at h
  obtain ⟨n, hn⟩:=MulArchimedean.arch (f x) h
  rw [←mapPow f y n] at hn
  refine ⟨n,?_⟩
  apply le_of_not_gt
  intro h'
  exact not_le_of_gt (hf h') hn⟩
end

section
variable [g:AddCommMonoid G] [og:LinearOrder G] [m:AddCommMonoid M] [om:PartialOrder M]
local instance (priority:=4000) cleanGAM : AddMonoid G := g.toAddMonoid
local instance (priority:=4000) cleanMAM : AddMonoid M := m.toAddMonoid
local instance (priority:=4000) cleanPGA : PartialOrder G := og.toPartialOrder
local instance (priority:=4000) cleanPreGA : Preorder G := og.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLGA : LE G := og.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanTGA : LT G := og.toPartialOrder.toPreorder.toLT
local instance (priority:=4000) cleanPreMA : Preorder M := om.toPreorder
local instance (priority:=4000) cleanLMA : LE M := om.toPreorder.toLE
local instance (priority:=4000) cleanTMA : LT M := om.toPreorder.toLT
variable [Archimedean M]
theorem addComap (f:G→+M) (hf:StrictMono f) : Archimedean G := ⟨by
  intro x y hy
  have h := hf hy
  rw [map_zero] at h
  obtain ⟨n, hn⟩:=Archimedean.arch (f x) h
  rw [←mapNsmul f y n] at hn
  refine ⟨n,?_⟩
  apply le_of_not_gt
  intro h'
  exact not_le_of_gt (hf h') hn⟩
end
end Peanlib.CloudArchComap
