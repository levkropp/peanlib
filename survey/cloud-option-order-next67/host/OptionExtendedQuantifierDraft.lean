-- Source-only finite outer-option quantifier transport, using actual PA tag.
import OptionExtendedLastRepairs
namespace Peanlib.CloudExtendedQuantifier
open Peanlib.CloudExtendedScalar Peanlib.OptionBasicExact
universe u
variable {α:Type u}
set_option maxHeartbeats 0

theorem botForallCoeLT {a:α} [Preorder α] {p:Option α→Prop} :
    (∀ x,WithBot.LT (some a) x→p x) ↔ ∀ b:α,a<b→p (some b) := by
  constructor
  · intro h b ab;exact h _ (WithBot.LT.coe_lt_coe ab)
  · intro h x e
    obtain hx|⟨b,hx⟩ := caseTag cert x
    · subst x;cases e
    subst x
    cases e with | coe_lt_coe e=>exact h b e

theorem botExistsCoeLT {a:α} [Preorder α] {p:Option α→Prop} :
    (∃ x,WithBot.LT (some a) x ∧ p x) ↔ ∃ b:α,a<b∧p (some b) := by
  constructor
  · intro ⟨x,e,h⟩
    obtain hx|⟨b,hx⟩ := caseTag cert x
    · subst x;cases e
    subst x
    cases e with | coe_lt_coe e=>exact ⟨b,e,h⟩
  · intro ⟨b,e,h⟩
    exact ⟨some b,WithBot.LT.coe_lt_coe e,h⟩

theorem botForallCoeLE {a:α} [Preorder α] {p:Option α→Prop} :
    (∀ x,WithBot.LE (some a) x→p x) ↔ ∀ b:α,a≤b→p (some b) := by
  constructor
  · intro h b ab;exact h _ (WithBot.LE.coe_le_coe ab)
  · intro h x e
    obtain hx|⟨b,hx⟩ := caseTag cert x
    · subst x;cases e
    subst x
    cases e with | coe_le_coe e=>exact h b e

theorem botExistsCoeLE {a:α} [Preorder α] {p:Option α→Prop} :
    (∃ x,WithBot.LE (some a) x ∧ p x) ↔ ∃ b:α,a≤b∧p (some b) := by
  constructor
  · intro ⟨x,e,h⟩
    obtain hx|⟨b,hx⟩ := caseTag cert x
    · subst x;cases e
    subst x
    cases e with | coe_le_coe e=>exact ⟨b,e,h⟩
  · intro ⟨b,e,h⟩
    exact ⟨some b,WithBot.LE.coe_le_coe e,h⟩

theorem topForallLTCoe {a:α} [Preorder α] {p:Option α→Prop} :
    (∀ x,WithBot.LT (α:=αᵒᵈ) (some a) x→p x) ↔ ∀ b:α,b<a→p (some b) :=
  @botForallCoeLT αᵒᵈ a _ p

theorem topExistsLTCoe {a:α} [Preorder α] {p:Option α→Prop} :
    (∃ x,WithBot.LT (α:=αᵒᵈ) (some a) x ∧ p x) ↔ ∃ b:α,b<a∧p (some b) :=
  @botExistsCoeLT αᵒᵈ a _ p

theorem topForallLECoe {a:α} [Preorder α] {p:Option α→Prop} :
    (∀ x,WithBot.LE (α:=αᵒᵈ) (some a) x→p x) ↔ ∀ b:α,b≤a→p (some b) :=
  @botForallCoeLE αᵒᵈ a _ p

theorem topExistsLECoe {a:α} [Preorder α] {p:Option α→Prop} :
    (∃ x,WithBot.LE (α:=αᵒᵈ) (some a) x ∧ p x) ↔ ∃ b:α,b≤a∧p (some b) :=
  @botExistsCoeLE αᵒᵈ a _ p

theorem botEqNoneForallLT [Preorder α] {x:Option α} :
    x=none ↔ ∀ b:α,WithBot.LT x (some b) := by
  constructor
  · intro h b;subst x;exact WithBot.LT.bot_lt b
  · intro h
    obtain hx|⟨a,hx⟩ := caseTag cert x
    · exact hx
    subst x
    have h' := h a
    cases h' with | coe_lt_coe h' => exact False.elim (lt_irrefl _ h')

theorem topEqNoneForallGT [Preorder α] {x:Option α} :
    x=none ↔ ∀ b:α,WithBot.LT (α:=αᵒᵈ) x (some b) :=
  @botEqNoneForallLT αᵒᵈ _ x

theorem botUnbotDLESelf [Preorder α] (x:Option α) (b:α) :
    WithBot.LE x (some (Peanlib.CloudExtendedObservers.getDCF b x)) := by
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x;exact WithBot.LE.bot_le _
  · subst x;exact WithBot.LE.coe_le_coe le_rfl

theorem topSelfLEUntopD [Preorder α] (x:Option α) (b:α) :
    WithBot.LE (α:=αᵒᵈ) x (some (Peanlib.CloudExtendedObservers.getDCF b x)) :=
  @botUnbotDLESelf αᵒᵈ _ x b

theorem botForallColeLEIff [Preorder α] [NoBotOrder α] {x y:Option α} :
    (∀ a:α,WithBot.LE (some a) x→WithBot.LE (some a) y) ↔ WithBot.LE x y := by
  constructor
  · intro h
    obtain hx|⟨a,hx⟩ := caseTag cert x
    · subst x;exact WithBot.LE.bot_le y
    · subst x;exact h a (WithBot.LE.coe_le_coe le_rfl)
  · intro h a e
    obtain hx|⟨b,hx⟩ := caseTag cert x
    · subst x;cases e
    subst x
    obtain hy|⟨c,hy⟩ := caseTag cert y
    · subst y;cases h
    subst y
    cases e with | coe_le_coe e =>
      cases h with | coe_le_coe h => exact WithBot.LE.coe_le_coe (le_trans e h)

theorem topForallLEColeIff [Preorder α] [NoTopOrder α] {x y:Option α} :
    (∀ a:α,WithBot.LE (α:=αᵒᵈ) (some a) x→WithBot.LE (α:=αᵒᵈ) (some a) y) ↔
    WithBot.LE (α:=αᵒᵈ) x y :=
  @botForallColeLEIff αᵒᵈ _ _ x y

theorem botEqForallColeLEIff [PartialOrder α] [NoBotOrder α] {x y:Option α}
    (h:∀ a:α,WithBot.LE (some a) x↔WithBot.LE (some a) y) : x=y := by
  have hxy := botForallColeLEIff.mp (fun a=>(h a).mp)
  have hyx := botForallColeLEIff.mp (fun a=>(h a).mpr)
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x
    cases hyx; rfl
  subst x
  obtain hy|⟨b,hy⟩ := caseTag cert y
  · subst y;cases hxy
  subst y
  cases hxy with | coe_le_coe hxy =>
    cases hyx with | coe_le_coe hyx => exact congrArg some (le_antisymm hxy hyx)

theorem topEqForallLEColeIff [PartialOrder α] [NoTopOrder α] {x y:Option α}
    (h:∀ a:α,WithBot.LE (α:=αᵒᵈ) (some a) x↔WithBot.LE (α:=αᵒᵈ) (some a) y) : x=y :=
  @botEqForallColeLEIff αᵒᵈ _ _ x y h
end Peanlib.CloudExtendedQuantifier
