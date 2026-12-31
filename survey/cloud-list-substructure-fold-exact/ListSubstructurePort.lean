import GroupPowerPort
import Mathlib.Algebra.Group.Submonoid.BigOperators

namespace Peanlib.CloudListSubstructure
open Peanlib.CloudNatCastMapPrime
universe u v

theorem genericProd {M:Type u} {B:Type v} [Monoid M] [SetLike B M] [SubmonoidClass B M]
    {S:B} {l:List M} (hl:∀ x∈l, x∈S) : l.prod∈S := by
  let P (n:Nat) := ∀ (xs:List M), xs.length=n → (∀ x∈xs,x∈S) → xs.prod∈S
  have h : ∀ n, P n := fun n=>propagate P
    (by intro xs h hx; cases xs with
        | nil=>exact OneMemClass.one_mem S
        | cons a as=>exact False.elim (Nat.noConfusion h))
    (by intro k ih xs h hx; cases xs with
        | nil=>exact OneMemClass.one_mem S
        | cons a as=>
          exact MulMemClass.mul_mem (hx a (.head _))
            (ih as (Nat.succ.inj h) (fun b hb=>hx b (.tail a hb)))) n
  exact h l.length l rfl hl

theorem genericSum {M:Type u} {B:Type v} [AddMonoid M] [SetLike B M] [AddSubmonoidClass B M]
    {S:B} {l:List M} (hl:∀ x∈l, x∈S) : l.sum∈S := by
  let P (n:Nat) := ∀ (xs:List M), xs.length=n → (∀ x∈xs,x∈S) → xs.sum∈S
  have h : ∀ n, P n := fun n=>propagate P
    (by intro xs h hx; cases xs with
        | nil=>exact ZeroMemClass.zero_mem S
        | cons a as=>exact False.elim (Nat.noConfusion h))
    (by intro k ih xs h hx; cases xs with
        | nil=>exact ZeroMemClass.zero_mem S
        | cons a as=>
          exact AddMemClass.add_mem (hx a (.head _))
            (ih as (Nat.succ.inj h) (fun b hb=>hx b (.tail a hb)))) n
  exact h l.length l rfl hl

theorem nominalProd {M:Type u} [Monoid M] (s:Submonoid M) {l:List M}
    (hl:∀ x∈l,x∈s) : l.prod∈s := genericProd hl

theorem nominalSum {M:Type u} [AddMonoid M] (s:AddSubmonoid M) {l:List M}
    (hl:∀ x∈l,x∈s) : l.sum∈s := genericSum hl

theorem genericCoeProd {M:Type u} {B:Type v} [Monoid M] [SetLike B M] [SubmonoidClass B M]
    {S:B} (l:List S) : (l.prod:M)=(l.map (↑)).prod := by
  let P (n:Nat) := ∀ (xs:List S), xs.length=n → (xs.prod:M)=(xs.map (↑)).prod
  have h : ∀ n, P n := fun n=>propagate P
    (by intro xs h; cases xs with
        | nil=>rfl
        | cons a as=>exact False.elim (Nat.noConfusion h))
    (by intro k ih xs h; cases xs with
        | nil=>rfl
        | cons a as=>exact congrArg (fun t:M=>(a:M)*t) (ih as (Nat.succ.inj h))) n
  exact h l.length l rfl

theorem genericCoeSum {M:Type u} {B:Type v} [AddMonoid M] [SetLike B M] [AddSubmonoidClass B M]
    {S:B} (l:List S) : (l.sum:M)=(l.map (↑)).sum := by
  let P (n:Nat) := ∀ (xs:List S), xs.length=n → (xs.sum:M)=(xs.map (↑)).sum
  have h : ∀ n, P n := fun n=>propagate P
    (by intro xs h; cases xs with
        | nil=>rfl
        | cons a as=>exact False.elim (Nat.noConfusion h))
    (by intro k ih xs h; cases xs with
        | nil=>rfl
        | cons a as=>exact congrArg (fun t:M=>(a:M)+t) (ih as (Nat.succ.inj h))) n
  exact h l.length l rfl

theorem nominalCoeProd {M:Type u} [Monoid M] (s:Submonoid M) (l:List s) :
    (l.prod:M)=(l.map (↑)).prod := genericCoeProd l

theorem nominalCoeSum {M:Type u} [AddMonoid M] (s:AddSubmonoid M) (l:List s) :
    (l.sum:M)=(l.map (↑)).sum := genericCoeSum l

end Peanlib.CloudListSubstructure
