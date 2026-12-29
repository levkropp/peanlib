-- The actual PA finite tag classifier governs bottom/top cases; original
-- component order and additive hypotheses are retained explicitly.
import OptionExtendedOrderInstancesDraft
namespace Peanlib.CloudOptionMixedAdd
open Peanlib.CloudExtendedScalar Peanlib.CloudExtendedOrder Peanlib.CloudExtendedOrderInstances Peanlib.OptionBasicExact
universe u
variable {α:Type u}
set_option maxHeartbeats 0
set_option linter.style.haveILetI false

private theorem botLTLE [Preorder α] {a b c:Option α}
    (h:WithBot.LT a b) (k:WithBot.LE b c) : WithBot.LT a c := by
  cases h with
  | bot_lt b => cases k with | coe_le_coe k => exact WithBot.LT.bot_lt _
  | coe_lt_coe h => cases k with | coe_le_coe k => exact WithBot.LT.coe_lt_coe (lt_of_lt_of_le h k)

private theorem botLELT [Preorder α] {a b c:Option α}
    (h:WithBot.LE a b) (k:WithBot.LT b c) : WithBot.LT a c := by
  cases h with
  | bot_le b =>
    cases k with
    | bot_lt c=>exact WithBot.LT.bot_lt _
    | coe_lt_coe k=>exact WithBot.LT.bot_lt _
  | coe_le_coe h =>
    cases k with | coe_lt_coe k=>exact WithBot.LT.coe_lt_coe (lt_of_le_of_lt h k)

private theorem botRightMonoUse [Add α] [LE α] [AddRightMono α] (z:Option α) {x y:Option α}
    (h:WithBot.LE x y) : WithBot.LE (plusCF x z) (plusCF y z) := by
  letI : AddRightMono (WithBot α) := botRightMono
  exact CovariantClass.elim (μ:=fun a b:WithBot α=>b+a) (r:=(·≤·)) z h

private theorem botLeftMonoUse [Add α] [LE α] [AddLeftMono α] (z:Option α) {x y:Option α}
    (h:WithBot.LE x y) : WithBot.LE (plusCF z x) (plusCF z y) := by
  letI : AddLeftMono (WithBot α) := botLeftMono
  exact CovariantClass.elim (μ:=fun a b:WithBot α=>a+b) (r:=(·≤·)) z h

theorem botAddLELT [Add α] {w x y z:Option α} [Preorder α] [AddLeftStrictMono α] [AddRightMono α]
    (hw:w≠none) (hwy:WithBot.LE w y) (hxz:WithBot.LT x z) :
    WithBot.LT (plusCF w x) (plusCF y z) :=
  botLTLE (botLTLiftLeft hw hxz) (botRightMonoUse z hwy)

theorem botAddLTLE [Add α] {w x y z:Option α} [Preorder α] [AddLeftMono α] [AddRightStrictMono α]
    (hx:x≠none) (hwy:WithBot.LT w y) (hxz:WithBot.LE x z) :
    WithBot.LT (plusCF w x) (plusCF y z) :=
  botLTLE (botLTLiftRight hx hwy) (botLeftMonoUse y hxz)

local instance dualAdd [Add α] : Add αᵒᵈ := ‹Add α›

private theorem topLELT [Preorder α] {a b c:Option α}
    (h:WithBot.LE (α:=αᵒᵈ) a b) (k:WithBot.LT (α:=αᵒᵈ) b c) : WithBot.LT (α:=αᵒᵈ) a c := by
  cases h with
  | bot_le b=>cases k with
    | bot_lt c=>exact WithBot.LT.bot_lt _
    | coe_lt_coe k=>exact WithBot.LT.bot_lt _
  | coe_le_coe h=>cases k with | coe_lt_coe k=>exact WithBot.LT.coe_lt_coe (@lt_of_lt_of_le α ‹Preorder α› _ _ _ k h)

private theorem topLTWeak [Preorder α] {a b:Option α} (h:WithBot.LT (α:=αᵒᵈ) a b) : WithBot.LE (α:=αᵒᵈ) a b := by
  cases h with
  | bot_lt b=>exact WithBot.LE.bot_le _
  | coe_lt_coe k=>exact WithBot.LE.coe_le_coe (@le_of_lt α ‹Preorder α› _ _ k)

private theorem topRightMonoUse [Add α] [LE α] [AddRightMono α] (z:Option α) {x y:Option α}
    (h:WithBot.LE (α:=αᵒᵈ) y x) : WithBot.LE (α:=αᵒᵈ) (plusCF y z) (plusCF x z) := by
  letI : AddRightMono (WithTop α) := topRightMono
  exact CovariantClass.elim (μ:=fun a b:WithTop α=>b+a) (r:=(·≤·)) z h

private theorem topLeftMonoUse [Add α] [LE α] [AddLeftMono α] (z:Option α) {x y:Option α}
    (h:WithBot.LE (α:=αᵒᵈ) y x) : WithBot.LE (α:=αᵒᵈ) (plusCF z y) (plusCF z x) := by
  letI : AddLeftMono (WithTop α) := topLeftMono
  exact CovariantClass.elim (μ:=fun a b:WithTop α=>a+b) (r:=(·≤·)) z h

theorem topAddLELT [Add α] {w x y z:Option α} [Preorder α] [AddLeftStrictMono α] [AddRightMono α]
    (hw:w≠none) (hwy:WithBot.LE (α:=αᵒᵈ) y w) (hxz:WithBot.LT (α:=αᵒᵈ) z x) :
    WithBot.LT (α:=αᵒᵈ) (plusCF y z) (plusCF w x) :=
  @topLELT α ‹Preorder α› _ _ _ (topRightMonoUse (α:=α) z hwy) (topLTLiftLeft (α:=α) hw hxz)

theorem topAddLTLE [Add α] {w x y z:Option α} [Preorder α] [AddLeftMono α] [AddRightStrictMono α]
    (hx:x≠none) (hwy:WithBot.LT (α:=αᵒᵈ) y w) (hxz:WithBot.LE (α:=αᵒᵈ) z x) :
    WithBot.LT (α:=αᵒᵈ) (plusCF y z) (plusCF w x) :=
  @topLELT α ‹Preorder α› _ _ _ (topLeftMonoUse (α:=α) y hxz) (topLTLiftRight (α:=α) hx hwy)

theorem topAddLTLT [Add α] {w x y z:Option α} [Preorder α] [AddLeftStrictMono α] [AddRightStrictMono α]
    (hxz:WithBot.LT (α:=αᵒᵈ) z x) (hyw:WithBot.LT (α:=αᵒᵈ) w y) :
    WithBot.LT (α:=αᵒᵈ) (plusCF z w) (plusCF x y) := by
  obtain hx|⟨a,hx⟩:=caseTag cert x
  · subst x;cases hxz
  subst x
  have first := topLTLiftLeft (α:=α) (x:=some a) (fun e=>by cases e) hyw
  obtain hw|⟨b,hw⟩:=caseTag cert w
  · subst w
    have second : WithBot.LE (α:=αᵒᵈ) (plusCF z none) (plusCF (some a) none) := by
      obtain hz|⟨c,hz⟩:=caseTag cert z <;> subst z <;>exact WithBot.LE.bot_le _
    exact @topLELT α ‹Preorder α› _ _ _ second first
  subst w
  have second:=topLTLiftRight (α:=α) (z:=some b) (fun e=>by cases e) hxz
  exact @topLELT α ‹Preorder α› _ _ _ (@topLTWeak α ‹Preorder α› _ _ second) first

theorem topExistsAdd [LE α] [Add α] [ExistsAddOfLE α] :
    ExistsAddOfLE (WithTop α) := by
  constructor
  intro a b h
  obtain ha|⟨x,ha⟩:=caseTag cert (show Option α from a)
  · change a=⊤ at ha;subst a
    obtain hb|⟨y,hb⟩:=caseTag cert (show Option α from b)
    · change b=⊤ at hb;subst b;exact ⟨⊤,rfl⟩
    change b=(y:WithTop α) at hb;subst b;cases h
  change a=(x:WithTop α) at ha;subst a
  obtain hb|⟨y,hb⟩:=caseTag cert (show Option α from b)
  · change b=⊤ at hb;subst b;exact ⟨⊤,rfl⟩
  change b=(y:WithTop α) at hb;subst b
  cases h with
  | coe_le_coe h=>obtain ⟨c,hc⟩:=@ExistsAddOfLE.exists_add_of_le α ‹Add α› ‹LE α› ‹ExistsAddOfLE α› x y h;exact ⟨(c:WithTop α),congrArg some hc⟩

end Peanlib.CloudOptionMixedAdd
