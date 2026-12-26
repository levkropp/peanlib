import Mathlib.Data.Nat.WithBot
import GraphHost
namespace Peanlib.WithBotView
open Peanlib.Compare
abbrev T := WithBot Nat
def tag : T → Nat | none => 0 | some n => n+1
def cleanAdd : T → T → T := Option.map₂ Nat.add
theorem tagEq (a b:T) : tag a=tag b ↔ a=b := by
  cases a <;> cases b
  · exact ⟨fun _=>rfl,fun _=>rfl⟩
  · constructor <;> intro h <;> cases h
  · constructor <;> intro h <;> cases h
  · exact ⟨fun h=>congrArg some (Nat.succ.inj h),fun h=>congrArg tag h⟩
instance optEqStable (a b:T) : Stable (a=b) := ⟨fun h=>(tagEq a b).mp (Stable.take fun no=>h fun e=>no ((tagEq a b).mpr e))⟩
instance optEqSplits (a b:T) : Splits (a=b) := by
  constructor
  by_cases h:tag a=tag b
  · exact Or.inl ((tagEq a b).mp h)
  · exact Or.inr (fun e=>h ((tagEq a b).mpr e))
theorem leTag (a b:T) : tag a≤tag b ↔ WithBot.LE a b := by
  cases a with
  | none => exact ⟨fun _=>WithBot.LE.bot_le _, fun _=>Nat.zero_le _⟩
  | some x =>
    cases b with
    | none => constructor <;> intro h <;> cases h
    | some y => exact ⟨fun h=>WithBot.LE.coe_le_coe (Nat.le_of_succ_le_succ h), fun h=>by cases h with | coe_le_coe h=>exact Nat.succ_le_succ h⟩
theorem ltTag (a b:T) : tag a<tag b ↔ WithBot.LT a b := by
  cases a with
  | none =>
    cases b with
    | none => constructor <;> intro h <;> cases h
    | some y => exact ⟨fun _=>WithBot.LT.bot_lt y,fun _=>Nat.succ_pos y⟩
  | some x =>
    cases b with
    | none => constructor <;> intro h <;> cases h
    | some y => exact ⟨fun h=>WithBot.LT.coe_lt_coe (Nat.lt_of_succ_lt_succ h), fun h=>by cases h with | coe_lt_coe h=>exact Nat.succ_lt_succ h⟩
instance botLEStable (a b:T) : Stable (WithBot.LE a b) := ⟨fun h=>(leTag a b).mp (Stable.take fun no=>h fun e=>no ((leTag a b).mpr e))⟩
instance botLTStable (a b:T) : Stable (WithBot.LT a b) := ⟨fun h=>(ltTag a b).mp (Stable.take fun no=>h fun e=>no ((ltTag a b).mpr e))⟩
instance optAndSplits {P Q:Prop} [Splits P] [Splits Q] : Splits (P∧Q) := by
  constructor
  cases Splits.split (P:=P) with
  | inl p => cases Splits.split (P:=Q) with
    | inl q => exact Or.inl ⟨p,q⟩
    | inr q => exact Or.inr (fun h=>q h.2)
  | inr p => exact Or.inr (fun h=>p h.1)
abbrev NPair (P Q:Prop) := (P→Q→False)→False
abbrev BotAdd (a b c:Nat) : Prop := NPair (a=0→c=0) (NPair (b=0→c=0) (∀ x y:Nat,a=x+1→b=y+1→c=x+y+1))
theorem addWitness (a b:T) : BotAdd (tag a) (tag b) (tag (cleanAdd a b)) := by
  intro k; apply k
  · intro h; cases a with
    | none => rfl
    | some a => cases h
  · intro k; apply k
    · intro h; cases b with
      | none => cases a <;> rfl
      | some b => cases h
    · intro x y hx hy
      cases a with
      | none => cases hx
      | some a => cases b with
        | none => cases hy
        | some b =>
          have e := Nat.succ.inj hx
          have f := Nat.succ.inj hy
          subst x; subst y; rfl
end Peanlib.WithBotView
#print axioms Peanlib.WithBotView.tagEq
#print axioms Peanlib.WithBotView.leTag
#print axioms Peanlib.WithBotView.ltTag
#print axioms Peanlib.WithBotView.addWitness

