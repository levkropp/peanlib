-- Finite two-cell PA graph yields endpoint equality and decomposition.
import GroupedPort
import Mathlib.Algebra.Order.Interval.Basic
namespace Peanlib.CloudIntervalPair
open Peanlib.ScopeProdPair
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
abbrev cert : Peanlib.SumBasicExact.Cert := Replay.exportedNegative
set_option maxHeartbeats 0

private theorem intervalEq [LE α] (s t : NonemptyInterval α)
    (h₁:s.fst=t.fst) (h₂:s.snd=t.snd) : s=t := by
  have hp : s.toProd=t.toProd := pairFromComponentsPA cert _ _ h₁ h₂
  cases s;cases t;cases hp;rfl

theorem toProdInjExact [LE α] : Function.Injective (NonemptyInterval.toProd : NonemptyInterval α→α×α) := by
  intro s t h
  obtain ⟨h₁,h₂⟩:=(pairEqPA cert _ _).mp h
  exact intervalEq s t h₁ h₂

theorem toDualProdInjExact [LE α] :
    Function.Injective (NonemptyInterval.toDualProd : NonemptyInterval α→αᵒᵈ×α) := by
  intro s t h
  exact toProdInjExact h

theorem subsingletonExact [LE α] [Subsingleton α] : Subsingleton (NonemptyInterval α) :=
  ⟨fun s t=>intervalEq s t (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

theorem pureInjExact [Preorder α] :
    Function.Injective (NonemptyInterval.pure : α→NonemptyInterval α) := by
  intro a b h
  have e := congrArg NonemptyInterval.toProd h
  exact ((pairEqPA cert _ _).mp e).1

theorem nontrivialExact [Preorder α] [Nontrivial α] : Nontrivial (NonemptyInterval α) := by
  obtain ⟨a,b,h⟩:= ‹Nontrivial α›.exists_pair_ne
  exact ⟨⟨NonemptyInterval.pure a,NonemptyInterval.pure b,fun e=>h (pureInjExact e)⟩⟩

theorem mapPureExact [Preorder α] [Preorder β] (f:α→o β) (a:α) :
    (NonemptyInterval.pure a).map f=NonemptyInterval.pure (f a) :=
  intervalEq _ _ rfl rfl

theorem mapMapExact [Preorder α] [Preorder β] [Preorder γ]
    (g:β→o γ) (f:α→o β) (s:NonemptyInterval α) :
    (s.map f).map g=s.map (g.comp f) :=
  intervalEq _ _ rfl rfl

theorem map2PureExact [Preorder α] [Preorder β] [Preorder γ]
    (f:α→β→γ) (h₀:∀ b,Monotone fun a=>f a b) (h₁:∀ a,Monotone (f a)) (a:α) (b:β) :
    NonemptyInterval.map₂ f h₀ h₁ (NonemptyInterval.pure a) (NonemptyInterval.pure b)=NonemptyInterval.pure (f a b) :=
  intervalEq _ _ rfl rfl

end Peanlib.CloudIntervalPair
