-- Source-only. The Option payload branch is chosen by the checked PA tag
-- classifier, never by decidability of arbitrary element relations.
import OptionExtendedScalarDraft
namespace Peanlib.CloudExtendedOrder
open Peanlib.CloudExtendedScalar Peanlib.OptionBasicExact
universe u
variable {α : Type u}
set_option maxHeartbeats 0

private theorem botReflectLeftLE [Add α] [LE α] {x y z : Option α}
    (refl : ∀ (a b c : α), a+b≤a+c → b≤c) (hx:x≠none) :
    WithBot.LE (plusCF x y) (plusCF x z) → WithBot.LE y z := by
  obtain he|⟨a,he⟩ := caseTag cert x
  · exact False.elim (hx he)
  subst x
  obtain he|⟨b,he⟩ := caseTag cert y
  · subst y; exact fun _ => WithBot.LE.bot_le z
  subst y
  obtain he|⟨c,he⟩ := caseTag cert z
  · subst z; intro h; cases h
  subst z
  intro h
  cases h with
  | coe_le_coe h => exact WithBot.LE.coe_le_coe (refl a b c h)

private theorem botReflectRightLE [Add α] [LE α] {x y z : Option α}
    (refl : ∀ (a b c : α), b+a≤c+a → b≤c) (hz:z≠none) :
    WithBot.LE (plusCF x z) (plusCF y z) → WithBot.LE x y := by
  obtain he|⟨a,he⟩ := caseTag cert z
  · exact False.elim (hz he)
  subst z
  obtain he|⟨b,he⟩ := caseTag cert x
  · subst x; exact fun _ => WithBot.LE.bot_le y
  subst x
  obtain he|⟨c,he⟩ := caseTag cert y
  · subst y; intro h; cases h
  subst y
  intro h
  cases h with
  | coe_le_coe h => exact WithBot.LE.coe_le_coe (refl a b c h)

private theorem botLiftLeftLE [Add α] [LE α] {x y z : Option α}
    (lift : ∀ (a b c : α), b≤c → a+b≤a+c) (hx:x≠none) :
    WithBot.LE y z → WithBot.LE (plusCF x y) (plusCF x z) := by
  obtain he|⟨a,he⟩ := caseTag cert x
  · exact False.elim (hx he)
  subst x
  intro h
  cases h with
  | bot_le => exact WithBot.LE.bot_le _
  | coe_le_coe h => exact WithBot.LE.coe_le_coe (lift a _ _ h)

private theorem botLiftRightLE [Add α] [LE α] {x y z : Option α}
    (lift : ∀ (a b c : α), b≤c → b+a≤c+a) (hz:z≠none) :
    WithBot.LE x y → WithBot.LE (plusCF x z) (plusCF y z) := by
  obtain he|⟨a,he⟩ := caseTag cert z
  · exact False.elim (hz he)
  subst z
  intro h
  cases h with
  | bot_le => exact WithBot.LE.bot_le _
  | coe_le_coe h => exact WithBot.LE.coe_le_coe (lift a _ _ h)

private theorem botReflectLeftLT [Add α] [LT α] {x y z : Option α}
    (refl : ∀ (a b c : α), a+b<a+c → b<c) (hx:x≠none) :
    WithBot.LT (plusCF x y) (plusCF x z) → WithBot.LT y z := by
  obtain he|⟨a,he⟩ := caseTag cert x
  · exact False.elim (hx he)
  subst x
  obtain h|⟨b,h⟩ := caseTag cert y
  · subst y
    obtain h|⟨c,h⟩ := caseTag cert z
    · subst z; intro h; cases h
    · subst z; exact fun _ => WithBot.LT.bot_lt c
  subst y
  obtain h|⟨c,h⟩ := caseTag cert z
  · subst z; intro h; cases h
  subst z
  intro h
  cases h with
  | coe_lt_coe h => exact WithBot.LT.coe_lt_coe (refl a b c h)

private theorem botReflectRightLT [Add α] [LT α] {x y z : Option α}
    (refl : ∀ (a b c : α), b+a<c+a → b<c) (hz:z≠none) :
    WithBot.LT (plusCF x z) (plusCF y z) → WithBot.LT x y := by
  obtain he|⟨a,he⟩ := caseTag cert z
  · exact False.elim (hz he)
  subst z
  obtain h|⟨b,h⟩ := caseTag cert x
  · subst x
    obtain h|⟨c,h⟩ := caseTag cert y
    · subst y; intro h; cases h
    · subst y; exact fun _ => WithBot.LT.bot_lt c
  subst x
  obtain h|⟨c,h⟩ := caseTag cert y
  · subst y; intro h; cases h
  subst y
  intro h
  cases h with
  | coe_lt_coe h => exact WithBot.LT.coe_lt_coe (refl a b c h)

private theorem botLiftLeftLT [Add α] [LT α] {x y z : Option α}
    (lift : ∀ (a b c : α), b<c → a+b<a+c) (hx:x≠none) :
    WithBot.LT y z → WithBot.LT (plusCF x y) (plusCF x z) := by
  obtain he|⟨a,he⟩ := caseTag cert x
  · exact False.elim (hx he)
  subst x
  intro h
  cases h with
  | bot_lt b => exact WithBot.LT.bot_lt (a+b)
  | coe_lt_coe h => exact WithBot.LT.coe_lt_coe (lift a _ _ h)

private theorem botLiftRightLT [Add α] [LT α] {x y z : Option α}
    (lift : ∀ (a b c : α), b<c → b+a<c+a) (hz:z≠none) :
    WithBot.LT x y → WithBot.LT (plusCF x z) (plusCF y z) := by
  obtain he|⟨a,he⟩ := caseTag cert z
  · exact False.elim (hz he)
  subst z
  intro h
  cases h with
  | bot_lt b => exact WithBot.LT.bot_lt (b+a)
  | coe_lt_coe h => exact WithBot.LT.coe_lt_coe (lift a _ _ h)

section Bottom
variable [Add α] {x y z : WithBot α}
theorem botLEReflectLeft [LE α] [AddLeftReflectLE α] (hx:x≠⊥) :
    x+y≤x+z → y≤z :=
  botReflectLeftLE (fun _ _ _ h=>AddLeftReflectLE.le_of_add_le_add_left h) hx

theorem botLEReflectRight [LE α] [AddRightReflectLE α] (hz:z≠⊥) :
    x+z≤y+z → x≤y :=
  botReflectRightLE (fun _ _ _ h=>AddRightReflectLE.le_of_add_le_add_right h) hz

theorem botLTLiftLeft [LT α] [AddLeftStrictMono α] (hx:x≠⊥) :
    y<z → x+y<x+z :=
  botLiftLeftLT (fun a _ _ h=>CovariantClass.elim a h) hx

theorem botLTLiftRight [LT α] [AddRightStrictMono α] (hz:z≠⊥) :
    x<y → x+z<y+z :=
  botLiftRightLT (fun a _ _ h=>CovariantClass.elim (μ:=fun a b:α=>b+a) (r:=(·<·)) a h) hz

theorem botLEIffLeft [LE α] [AddLeftMono α] [AddLeftReflectLE α] (hx:x≠⊥) :
    x+y≤x+z ↔ y≤z :=
  ⟨botLEReflectLeft hx,botLiftLeftLE (fun a _ _ h=>CovariantClass.elim a h) hx⟩

theorem botLEIffRight [LE α] [AddRightMono α] [AddRightReflectLE α] (hz:z≠⊥) :
    x+z≤y+z ↔ x≤y :=
  ⟨botLEReflectRight hz,botLiftRightLE (fun a _ _ h=>CovariantClass.elim (μ:=fun a b:α=>b+a) (r:=(·≤·)) a h) hz⟩

theorem botLTIffLeft [LT α] [AddLeftStrictMono α] [AddLeftReflectLT α] (hx:x≠⊥) :
    x+y<x+z ↔ y<z :=
  ⟨botReflectLeftLT (fun a _ _ h=>ContravariantClass.elim a h) hx,botLTLiftLeft hx⟩

theorem botLTIffRight [LT α] [AddRightStrictMono α] [AddRightReflectLT α] (hz:z≠⊥) :
    x+z<y+z ↔ x<y :=
  ⟨botReflectRightLT (fun a _ _ h=>ContravariantClass.elim (μ:=fun a b:α=>b+a) (r:=(·<·)) a h) hz,botLTLiftRight hz⟩
end Bottom

section Top
variable [Add α] {x y z : WithTop α}
local instance dualAdd : Add αᵒᵈ := ‹Add α›
theorem topLEReflectLeft [LE α] [AddLeftReflectLE α] (hx:x≠⊤) :
    x+y≤x+z → y≤z :=
  @botReflectLeftLE αᵒᵈ _ _ x z y
    (fun _ _ _ h=>AddLeftReflectLE.le_of_add_le_add_left (M:=α) h) hx

theorem topLEReflectRight [LE α] [AddRightReflectLE α] (hz:z≠⊤) :
    x+z≤y+z → x≤y :=
  @botReflectRightLE αᵒᵈ _ _ y x z
    (fun _ _ _ h=>AddRightReflectLE.le_of_add_le_add_right (M:=α) h) hz

theorem topLTLiftLeft [LT α] [AddLeftStrictMono α] (hx:x≠⊤) :
    y<z → x+y<x+z :=
  @botLiftLeftLT αᵒᵈ _ _ x z y
    (fun a _ _ h=>CovariantClass.elim (μ:=fun a b:α=>a+b) (r:=(·<·)) (a:α) h) hx

theorem topLTLiftRight [LT α] [AddRightStrictMono α] (hz:z≠⊤) :
    x<y → x+z<y+z :=
  @botLiftRightLT αᵒᵈ _ _ y x z
    (fun a _ _ h=>CovariantClass.elim (μ:=fun a b:α=>b+a) (r:=(·<·)) (a:α) h) hz

theorem topLEIffLeft [LE α] [AddLeftMono α] [AddLeftReflectLE α] (hx:x≠⊤) :
    x+y≤x+z ↔ y≤z :=
  ⟨topLEReflectLeft hx,@botLiftLeftLE αᵒᵈ _ _ x z y
    (fun a _ _ h=>CovariantClass.elim (μ:=fun a b:α=>a+b) (r:=(·≤·)) (a:α) h) hx⟩

theorem topLEIffRight [LE α] [AddRightMono α] [AddRightReflectLE α] (hz:z≠⊤) :
    x+z≤y+z ↔ x≤y :=
  ⟨topLEReflectRight hz,@botLiftRightLE αᵒᵈ _ _ y x z
    (fun a _ _ h=>CovariantClass.elim (μ:=fun a b:α=>b+a) (r:=(·≤·)) (a:α) h) hz⟩

theorem topLTIffLeft [LT α] [AddLeftStrictMono α] [AddLeftReflectLT α] (hx:x≠⊤) :
    x+y<x+z ↔ y<z :=
  ⟨@botReflectLeftLT αᵒᵈ _ _ x z y
    (fun a _ _ h=>ContravariantClass.elim (μ:=fun a b:α=>a+b) (r:=(·<·)) (a:α) h) hx,topLTLiftLeft hx⟩

theorem topLTIffRight [LT α] [AddRightStrictMono α] [AddRightReflectLT α] (hz:z≠⊤) :
    x+z<y+z ↔ x<y :=
  ⟨@botReflectRightLT αᵒᵈ _ _ y x z
    (fun a _ _ h=>ContravariantClass.elim (μ:=fun a b:α=>b+a) (r:=(·<·)) (a:α) h) hz,topLTLiftRight hz⟩
end Top
end Peanlib.CloudExtendedOrder
