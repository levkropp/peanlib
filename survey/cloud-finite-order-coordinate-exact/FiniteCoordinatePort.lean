import FiniteOrderPort
import Mathlib.GroupTheory.OrderOfElement
namespace Peanlib.CloudFiniteCoordinate
open Peanlib.CloudNatCastMapPrime Peanlib.CloudFiniteOrder Function
universe u v

section Pi
variable {I:Type u} {A:I→Type v} [∀ i,Monoid (A i)] {x:∀ i,A i}
def piFinMul (x:∀ i,A i) : Prop :=
  ∃ n:Nat,0<n∧(fun y:∀ i,A i=>fun i=>x i * y i)^[n] (fun i=>1)=(fun i=>1)
theorem piIterMul (x:∀ i,A i) (n:Nat) (y:∀ i,A i) (i:I) :
    ((fun y:∀ i,A i=>fun i=>x i*y i)^[n] y) i=(x i*·)^[n] (y i) := by
  refine propagate (fun k=>∀ y:∀ i,A i,∀ i:I,((fun y:∀ i,A i=>fun i=>x i*y i)^[k] y) i=(x i*·)^[k] (y i)) ?_ ?_ n y i
  · intros;rfl
  · intro k ih y i
    change ((fun y:∀ i,A i=>fun i=>x i*y i)^[k] (fun i=>x i*y i)) i=(x i*·)^[k] (x i*y i)
    exact ih _ _
theorem finMulApply (h:piFinMul x) : ∀ i, IsOfFinOrder (x i) := by
  intro i
  obtain ⟨n,hn,he⟩:=h
  refine ⟨n,hn,?_⟩
  change (x i*·)^[n] 1=1
  exact (piIterMul x n (fun i=>1) i).symm.trans (congrFun he i)
end Pi

section AddPi
variable {I:Type u} {A:I→Type v} [∀ i,AddMonoid (A i)] {x:∀ i,A i}
def piFinAdd (x:∀ i,A i) : Prop :=
  ∃ n:Nat,0<n∧(fun y:∀ i,A i=>fun i=>x i + y i)^[n] (fun i=>0)=(fun i=>0)
theorem piIterAdd (x:∀ i,A i) (n:Nat) (y:∀ i,A i) (i:I) :
    ((fun y:∀ i,A i=>fun i=>x i+y i)^[n] y) i=(x i+·)^[n] (y i) := by
  refine propagate (fun k=>∀ y:∀ i,A i,∀ i:I,((fun y:∀ i,A i=>fun i=>x i+y i)^[k] y) i=(x i+·)^[k] (y i)) ?_ ?_ n y i
  · intros;rfl
  · intro k ih y i
    change ((fun y:∀ i,A i=>fun i=>x i+y i)^[k] (fun i=>x i+y i)) i=(x i+·)^[k] (x i+y i)
    exact ih _ _
theorem finAddApply (h:piFinAdd x) : ∀ i, IsOfFinAddOrder (x i) := by
  intro i
  obtain ⟨n,hn,he⟩:=h
  refine ⟨n,hn,?_⟩
  change (x i+·)^[n] 0=0
  exact (piIterAdd x n (fun i=>0) i).symm.trans (congrFun he i)
end AddPi

section Units
variable {M:Type u} [Monoid M] {x:Mˣ}
local instance (priority:=4000) cleanUnitMul : Mul Mˣ := Units.instMulOneClass.toMul
local instance (priority:=4000) cleanUnitOne : One Mˣ := Units.instMulOneClass.toOne
def unitFinMul (x:Mˣ) : Prop := ∃ n:Nat,0<n∧(x*·)^[n] 1=1
private theorem valIterMul (x:Mˣ) (n:Nat) (y:Mˣ) : ((x*·)^[n] y).val=(x.val*·)^[n] y.val := by
  refine propagate (fun k=>∀ y:Mˣ,((x*·)^[k] y).val=(x.val*·)^[k] y.val) ?_ ?_ n y
  · intros;rfl
  · intro k ih y
    change ((x*·)^[k] (x*y)).val=(x.val*·)^[k] (x.val*y.val)
    exact ih _
theorem finUnitVal : IsOfFinOrder x.val ↔ unitFinMul x := by
  constructor
  · intro ⟨n,hn,he⟩
    refine ⟨n,hn,?_⟩
    apply Units.ext
    exact (valIterMul x n 1).trans he
  · intro ⟨n,hn,he⟩
    exact ⟨n,hn,(valIterMul x n 1).symm.trans (congrArg Units.val he)⟩
end Units

section AddUnits
variable {M:Type u} [AddMonoid M] {x:AddUnits M}
local instance (priority:=4000) cleanUnitAdd : Add (AddUnits M) := AddUnits.instAddZeroClass.toAdd
local instance (priority:=4000) cleanUnitZero : Zero (AddUnits M) := AddUnits.instAddZeroClass.toZero
def unitFinAdd (x:AddUnits M) : Prop := ∃ n:Nat,0<n∧(x+·)^[n] 0=0
private theorem valIterAdd (x:AddUnits M) (n:Nat) (y:AddUnits M) : ((x+·)^[n] y).val=(x.val+·)^[n] y.val := by
  refine propagate (fun k=>∀ y:AddUnits M,((x+·)^[k] y).val=(x.val+·)^[k] y.val) ?_ ?_ n y
  · intros;rfl
  · intro k ih y
    change ((x+·)^[k] (x+y)).val=(x.val+·)^[k] (x.val+y.val)
    exact ih _
theorem finAddUnitVal : IsOfFinAddOrder x.val ↔ unitFinAdd x := by
  constructor
  · intro ⟨n,hn,he⟩
    refine ⟨n,hn,?_⟩
    apply AddUnits.ext
    exact (valIterAdd x n 0).trans he
  · intro ⟨n,hn,he⟩
    exact ⟨n,hn,(valIterAdd x n 0).symm.trans (congrArg AddUnits.val he)⟩
end AddUnits
end Peanlib.CloudFiniteCoordinate
