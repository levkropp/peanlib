-- Source-only finite cancellation boundary cases. The supplied Nonempty
-- witness is eliminated into Prop, no Classical.arbitrary.
import OptionExtendedOrderDraft
import OptionExtendedRelationDraft
namespace Peanlib.CloudExtendedCancel
open Peanlib.CloudExtendedScalar Peanlib.CloudExtendedOrder
open Peanlib.CloudExtendedObservers Peanlib.CloudExtendedRelation
open Peanlib.OptionBasicExact
universe u
variable {α : Type u}
set_option maxHeartbeats 0

section Bottom
variable [Add α] {x : WithBot α}

theorem botCancellableNe [LE α] [AddLeftReflectLE α] (hx:x≠⊥) :
    AddLECancellable x :=
  fun _ _ h=>botLEReflectLeft hx h

theorem botCancellableCoe [LE α] [AddLeftReflectLE α] (a:α) :
    AddLECancellable (a:WithBot α) :=
  botCancellableNe (fun e=>by exact nomatch e)

theorem botCancellableIff [Nonempty α] [Preorder α] [AddLeftReflectLE α] :
    AddLECancellable x ↔ x≠⊥ := by
  constructor
  · intro h hx
    subst x
    obtain ⟨a⟩ := (inferInstance:Nonempty α)
    have bad : (a:WithBot α)≤⊥ := @h (a:WithBot α) ⊥ (show WithBot.LE none none from WithBot.LE.bot_le none)
    change WithBot.LE (some a) none at bad
    cases bad
  · exact botCancellableNe
end Bottom

section Top
variable [Add α] {x : WithTop α}

theorem topCancellableNe [LE α] [AddLeftReflectLE α] (hx:x≠⊤) :
    AddLECancellable x :=
  fun _ _ h=>topLEReflectLeft hx h

theorem topCancellableCoe [LE α] [AddLeftReflectLE α] (a:α) :
    AddLECancellable (a:WithTop α) :=
  topCancellableNe (fun e=>by exact nomatch e)

theorem topCancellableIff [Nonempty α] [Preorder α] [AddLeftReflectLE α] :
    AddLECancellable x ↔ x≠⊤ := by
  constructor
  · intro h hx
    subst x
    obtain ⟨a⟩ := (inferInstance:Nonempty α)
    have bad : (⊤:WithTop α)≤a := @h ⊤ (a:WithTop α)
      (show WithBot.LE (α:=αᵒᵈ) none none from WithBot.LE.bot_le none)
    change WithBot.LE (α:=αᵒᵈ) (some a) none at bad
    cases bad
  · exact topCancellableNe

theorem topCancellableLT [Preorder α] [AddLeftReflectLE α] (hx:x<⊤) :
    AddLECancellable x :=
  topCancellableNe (topLTNoneIff.mp hx)

end Top

-- Three real tags: outer bottom, finite outer value carrying inner top,
-- and finite outer value carrying a finite payload. Both guards remain.
theorem nestedRightIff [Add α] [LE α] [AddRightMono α] [AddRightReflectLE α]
    {a b c : WithBot (WithTop α)} (hc:c≠⊥) (hc':c≠⊤) :
    a+c≤b+c ↔ a≤b := by
  obtain h|⟨t,h⟩ := caseTag cert c
  · exact False.elim (hc h)
  subst c
  have ht : (t:WithTop α)≠⊤ := fun e=>hc' (congrArg some e)
  obtain h|⟨x,h⟩ := caseTag cert a
  · subst a
    exact ⟨fun _=>WithBot.LE.bot_le b,fun _=>WithBot.LE.bot_le ((b:WithBot (WithTop α))+(t:WithBot (WithTop α)))⟩
  subst a
  obtain h|⟨y,h⟩ := caseTag cert b
  · subst b
    constructor
    · intro h; cases h
    · intro h; cases h
  subst b
  constructor
  · intro h
    change WithBot.LE (some (x+t)) (some (y+t)) at h
    cases h with
    | coe_le_coe h => exact WithBot.LE.coe_le_coe ((topLEIffRight ht).mp h)
  · intro h
    change WithBot.LE (some x) (some y) at h
    cases h with
    | coe_le_coe h => exact WithBot.LE.coe_le_coe ((topLEIffRight ht).mpr h)
end Peanlib.CloudExtendedCancel
