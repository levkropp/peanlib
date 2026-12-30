import OptionBasicExact
import Replay
import Mathlib.Order.WithBot
namespace Peanlib.CloudWithBotWitness
open Peanlib.OptionBasicExact
universe u
variable {α:Type u}
set_option maxHeartbeats 0
private abbrev cert : Cert := Replay.exportedNegative
private theorem someLEsome [LE α] {a b:α} : WithBot.LE (some a) (some b) ↔ a≤b :=
  ⟨fun h=>by cases h with | coe_le_coe h=>exact h,WithBot.LE.coe_le_coe⟩
private theorem someLTsome [LT α] {a b:α} : WithBot.LT (some a) (some b) ↔ a<b :=
  ⟨fun h=>by cases h with | coe_lt_coe h=>exact h,WithBot.LT.coe_lt_coe⟩
private def topLT [LT α] (x y:Option α) : Prop := WithBot.LT (α:=αᵒᵈ) y x
private def topLE [LE α] (x y:Option α) : Prop := WithBot.LE (α:=αᵒᵈ) y x

theorem botLtDef [LT α] {x y:Option α} : WithBot.LT x y ↔ (x=none∧∃ b:α,y=some b)∨∃ a b:α,a<b∧x=some a∧y=some b := by
  constructor
  · intro h
    obtain hx|⟨a,hx⟩:=caseTag cert x
    · subst x
      obtain hy|⟨b,hy⟩:=caseTag cert y
      · subst y;cases h
      · exact Or.inl ⟨rfl,b,hy⟩
    · subst x
      obtain hy|⟨b,hy⟩:=caseTag cert y
      · subst y;cases h
      · subst y;exact Or.inr ⟨a,b,someLTsome.mp h,rfl,rfl⟩
  · intro h
    rcases h with ⟨rfl,b,rfl⟩|⟨a,b,hab,rfl,rfl⟩
    · exact WithBot.LT.bot_lt b
    · exact WithBot.LT.coe_lt_coe hab

theorem topLtDefPrime [LT α] {x y:Option α} : topLT x y ↔ (y=none∧∃ a:α,x=some a)∨∃ b a:α,a<b∧y=some b∧x=some a :=
  botLtDef (α:=αᵒᵈ) (x:=y) (y:=x)
theorem topLtDef [LT α] {x y:Option α} : topLT x y ↔ ((∃ a:α,x=some a)∧y=none)∨∃ a b:α,a<b∧x=some a∧y=some b := by
  constructor
  · intro h
    obtain q|⟨b,a,q⟩:=topLtDefPrime.mp h
    · exact Or.inl ⟨q.2,q.1⟩
    · exact Or.inr ⟨a,b,q.1,q.2.2,q.2.1⟩
  · intro h
    apply topLtDefPrime.mpr
    obtain q|⟨a,b,q⟩:=h
    · exact Or.inl ⟨q.2,q.1⟩
    · exact Or.inr ⟨b,a,q.1,q.2.2,q.2.1⟩

theorem ltCoe {b:α} [LT α] {x:Option α} : WithBot.LT x (some b) ↔ ∀ a:α,x=some a→a<b := by
  constructor
  · intro h a he;subst x;exact someLTsome.mp h
  · intro h
    obtain hx|⟨a,hx⟩:=caseTag cert x
    · subst x;exact WithBot.LT.bot_lt b
    · subst x;exact WithBot.LT.coe_lt_coe (h a rfl)

section PreorderSource
variable [Preorder α]
local instance (priority := 3000) suppliedLE : LE α := @Preorder.toLE α ‹Preorder α›
local instance (priority := 3000) suppliedLT : LT α := @Preorder.toLT α ‹Preorder α›

theorem ltCoeBot {x:Option α} [OrderBot α] : WithBot.LT x (some (⊥:α)) ↔ x=none := by
  constructor
  · intro h
    obtain hx|⟨a,hx⟩:=caseTag cert x
    · exact hx
    · subst x;exact False.elim (not_le_of_gt (someLTsome.mp h) (OrderBot.bot_le a))
  · intro h;subst x;exact WithBot.LT.bot_lt (⊥:α)

theorem eqBotForall {x:Option α} [NoBotOrder α] : x=none↔∀ b:α,WithBot.LE x (some b) := by
  constructor
  · intro h;subst x;exact fun b=>WithBot.LE.bot_le (some b)
  · intro h
    obtain hx|⟨a,hx⟩:=caseTag cert x
    · exact hx
    · subst x
      obtain ⟨b,hb⟩:=NoBotOrder.exists_not_ge a
      exact False.elim (hb (someLEsome.mp (h b)))

theorem forallLeCoe {x y:Option α} [NoBotOrder α] : (∀ a:α,WithBot.LE y (some a)→WithBot.LE x (some a))↔WithBot.LE x y := by
  constructor
  · intro h
    obtain hy|⟨b,hy⟩:=caseTag cert y
    · subst y
      have hx:x=none:=(eqBotForall (x:=x)).mpr (fun a=>h a (WithBot.LE.bot_le (some a)))
      subst x;exact WithBot.LE.bot_le none
    · subst y;exact h b (WithBot.LE.coe_le_coe le_rfl)
  · intro h a hy
    cases h with
    | bot_le _=>exact WithBot.LE.bot_le (some a)
    | coe_le_coe hab=>exact WithBot.LE.coe_le_coe (le_trans hab (someLEsome.mp hy))
end PreorderSource
section PartialSource
variable [PartialOrder α]
local instance (priority := 3000) suppliedPreorder : Preorder α := @PartialOrder.toPreorder α ‹PartialOrder α›
local instance (priority := 3000) suppliedLEP : LE α := @Preorder.toLE α suppliedPreorder
local instance (priority := 3000) suppliedLTP : LT α := @Preorder.toLT α suppliedPreorder
private theorem botAntisymm {x y:Option α} (h:WithBot.LE x y) (k:WithBot.LE y x) : x=y := by
  obtain hx|⟨a,hx⟩:=caseTag cert x <;> obtain hy|⟨b,hy⟩:=caseTag cert y
  · exact hx.trans hy.symm
  · subst x;subst y;cases k
  · subst x;subst y;cases h
  · subst x;subst y;exact congrArg some (le_antisymm (someLEsome.mp h) (someLEsome.mp k))
theorem eqByUpperCoe {x y:Option α} [NoBotOrder α] (h:∀ a:α,WithBot.LE x (some a)↔WithBot.LE y (some a)) : x=y :=
  botAntisymm (forallLeCoe.mp fun a=>(h a).mpr) (forallLeCoe.mp fun a=>(h a).mp)
end PartialSource



section Between
variable [Preorder α] [DenselyOrdered α] [NoMinOrder α]
local instance (priority := 3000) suppliedLEBetween : LE α := @Preorder.toLE α ‹Preorder α›
local instance (priority := 3000) suppliedLTBetween : LT α := @Preorder.toLT α ‹Preorder α›
theorem botBetween {a b:Option α} : WithBot.LT a b↔∃ x:α,WithBot.LT a (some x)∧WithBot.LT (some x) b := by
  constructor
  · intro h
    obtain ha|⟨x,ha⟩:=caseTag cert a <;> obtain hb|⟨y,hb⟩:=caseTag cert b
    · subst a;subst b;cases h
    · subst a;subst b;obtain ⟨z,hz⟩:=NoMinOrder.exists_lt y;exact ⟨z,WithBot.LT.bot_lt z,WithBot.LT.coe_lt_coe hz⟩
    · subst a;subst b;cases h
    · subst a;subst b;obtain ⟨z,hxz,hzy⟩:=DenselyOrdered.dense x y (someLTsome.mp h);exact ⟨z,WithBot.LT.coe_lt_coe hxz,WithBot.LT.coe_lt_coe hzy⟩
  · rintro ⟨x,hax,hxb⟩
    obtain ha|⟨y,ha⟩:=caseTag cert a <;> obtain hb|⟨z,hb⟩:=caseTag cert b
    · subst a;subst b;cases hxb
    · subst a;subst b;exact WithBot.LT.bot_lt z
    · subst a;subst b;cases hxb
    · subst a;subst b;exact WithBot.LT.coe_lt_coe (lt_trans (someLTsome.mp hax) (someLTsome.mp hxb))
theorem botBetweenPrime {a b:Option α} : WithBot.LT a b↔∃ x:α,WithBot.LT (some x) b∧WithBot.LT a (some x) := by
  exact ⟨fun h=>let ⟨x,a,b⟩:=botBetween.mp h;⟨x,b,a⟩,fun ⟨x,b,a⟩=>botBetween.mpr ⟨x,a,b⟩⟩
end Between
end Peanlib.CloudWithBotWitness
