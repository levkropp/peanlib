-- Source-only candidates: finite tag elimination with explicitly supplied order.
import OptionExtendedLastRepairs
namespace Peanlib.CloudExtendedPayloadOrder
open Peanlib.CloudExtendedScalar Peanlib.OptionBasicExact
universe u
variable {α:Type u}
set_option maxHeartbeats 0

theorem botMax [LE α] {a:α} (h:IsMax a) : @IsMax (Option α) ⟨WithBot.LE⟩ (some a) := by
  intro x e
  obtain hx|⟨b,hx⟩ := caseTag cert x
  · subst x;cases e
  subst x
  cases e with | coe_le_coe e => exact WithBot.LE.coe_le_coe (h e)

theorem topMin [LE α] {a:α} (h:IsMin a) : @IsMin (Option α) ⟨fun x y => WithBot.LE (α:=αᵒᵈ) y x⟩ (some a) := by
  exact @botMax αᵒᵈ _ a h

theorem botDefaultMono [LE α] {a:α} {x y:Option α} (hx:x≠none) (h:WithBot.LE x y) :
    x.getD a ≤ y.getD a := by
  obtain h0|⟨c,h0⟩ := caseTag cert x
  · exact (hx h0).elim
  subst x
  obtain hy|⟨d,hy⟩ := caseTag cert y
  · subst y;cases h
  subst y
  cases h with | coe_le_coe h=>exact h

theorem topDefaultMono [LE α] {a:α} {x y:Option α} (hy:y≠none)
    (h:WithBot.LE (α:=αᵒᵈ) y x) : x.getD a ≤ y.getD a :=
  @botDefaultMono αᵒᵈ _ a y x hy h

theorem botLEDefaultIff [LE α] {a b:α} {x:Option α} (hx:x≠none) :
    b ≤ x.getD a ↔ WithBot.LE (some b) x := by
  obtain h|⟨c,h⟩ := caseTag cert x
  · exact (hx h).elim
  subst x
  exact ⟨WithBot.LE.coe_le_coe,fun e=>by cases e with | coe_le_coe e=>exact e⟩

theorem botDefaultLEIff [LE α] {a b:α} {x:Option α} (hx:x=none→a≤b) :
    x.getD a ≤ b ↔ WithBot.LE x (some b) := by
  obtain h|⟨c,h⟩ := caseTag cert x
  · subst x;exact ⟨fun _=>WithBot.LE.bot_le (some b),fun _=>hx rfl⟩
  subst x
  exact ⟨WithBot.LE.coe_le_coe,fun e=>by cases e with | coe_le_coe e=>exact e⟩

theorem botLTDefaultIff [LT α] {a b:α} {x:Option α} (hx:x≠none) :
    b < x.getD a ↔ WithBot.LT (some b) x := by
  obtain h|⟨c,h⟩ := caseTag cert x
  · exact (hx h).elim
  subst x
  exact ⟨WithBot.LT.coe_lt_coe,fun e=>by cases e with | coe_lt_coe e=>exact e⟩

theorem botDefaultLTIff [LT α] {a b:α} {x:Option α} (hx:x=none→a<b) :
    x.getD a < b ↔ WithBot.LT x (some b) := by
  obtain h|⟨c,h⟩ := caseTag cert x
  · subst x;exact ⟨fun _=>WithBot.LT.bot_lt b,fun _=>hx rfl⟩
  subst x
  exact ⟨WithBot.LT.coe_lt_coe,fun e=>by cases e with | coe_lt_coe e=>exact e⟩

theorem botLEDefault [PartialOrder α] {a b:α} {y:Option α} (hy:WithBot.LE (some b) y) :
    b ≤ y.getD a := by
  obtain h|⟨c,h⟩ := caseTag cert y
  · subst y;cases hy
  subst y
  cases hy with |coe_le_coe e=>exact e

theorem botLTIffExistsCole [LT α] {x y:Option α} :
    WithBot.LT x y ↔ ∃ b:α,y=some b ∧ WithBot.LT x (some b) := by
  constructor
  · intro h
    obtain hy|⟨b,hy⟩ := caseTag cert y
    · subst y;cases h
    subst y
    exact ⟨b,rfl,h⟩
  · intro ⟨b,hy,h⟩;subst y;exact h

theorem topLTIffExistsCole [LT α] {x y:Option α} :
    WithBot.LT (α:=αᵒᵈ) y x ↔ ∃ b:α,x=some b ∧ WithBot.LT (α:=αᵒᵈ) y (some b) :=
  @botLTIffExistsCole αᵒᵈ _ y x
end Peanlib.CloudExtendedPayloadOrder
