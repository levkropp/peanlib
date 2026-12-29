-- Source-only; finite optional tag lifting of supplied native operations.
import OptionExtendedLastRepairs
namespace Peanlib.CloudExtendedOrderInstances
open Peanlib.CloudExtendedScalar Peanlib.CloudExtendedOrder Peanlib.OptionBasicExact
universe u v
variable {α:Type u} {β:Type v}
set_option maxHeartbeats 0

private theorem botLeftMonoCore [Add α] [LE α]
    (lift:∀ (a b c:α),b≤c→a+b≤a+c) (x:Option α) {y z:Option α}
    (h:WithBot.LE y z) : WithBot.LE (plusCF x y) (plusCF x z) := by
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x;exact WithBot.LE.bot_le none
  subst x
  cases h with
  | bot_le => exact WithBot.LE.bot_le _
  | coe_le_coe h => exact WithBot.LE.coe_le_coe (lift a _ _ h)

private theorem botRightMonoCore [Add α] [LE α]
    (lift:∀ (a b c:α),b≤c→b+a≤c+a) (z:Option α) {x y:Option α}
    (h:WithBot.LE x y) : WithBot.LE (plusCF x z) (plusCF y z) := by
  obtain hz|⟨a,hz⟩ := caseTag cert z
  · subst z
    obtain hx|⟨b,hx⟩ := caseTag cert x
    · subst x;exact WithBot.LE.bot_le _
    subst x
    obtain hy|⟨c,hy⟩ := caseTag cert y <;> subst y <;> exact WithBot.LE.bot_le none
  subst z
  cases h with
  | bot_le => exact WithBot.LE.bot_le _
  | coe_le_coe h => exact WithBot.LE.coe_le_coe (lift a _ _ h)

private theorem botLeftReflectLTCore [Add α] [LT α]
    (refl:∀ (a b c:α),a+b<a+c→b<c) (x:Option α) {y z:Option α}
    (h:WithBot.LT (plusCF x y) (plusCF x z)) : WithBot.LT y z := by
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x;cases h
  subst x
  obtain hy|⟨b,hy⟩ := caseTag cert y
  · subst y
    obtain hz|⟨c,hz⟩ := caseTag cert z
    · subst z;cases h
    · subst z;exact WithBot.LT.bot_lt c
  subst y
  obtain hz|⟨c,hz⟩ := caseTag cert z
  · subst z;cases h
  subst z
  cases h with
  | coe_lt_coe h => exact WithBot.LT.coe_lt_coe (refl a b c h)

private theorem botRightReflectLTCore [Add α] [LT α]
    (refl:∀ (a b c:α),b+a<c+a→b<c) (z:Option α) {x y:Option α}
    (h:WithBot.LT (plusCF x z) (plusCF y z)) : WithBot.LT x y := by
  obtain hz|⟨a,hz⟩ := caseTag cert z
  · subst z
    obtain hx|⟨b,hx⟩ := caseTag cert x <;> subst x <;>
      obtain hy|⟨c,hy⟩ := caseTag cert y <;> subst y <;> cases h
  subst z
  obtain hx|⟨b,hx⟩ := caseTag cert x
  · subst x
    obtain hy|⟨c,hy⟩ := caseTag cert y
    · subst y;cases h
    · subst y;exact WithBot.LT.bot_lt c
  subst x
  obtain hy|⟨c,hy⟩ := caseTag cert y
  · subst y;cases h
  subst y
  cases h with
  | coe_lt_coe h => exact WithBot.LT.coe_lt_coe (refl a b c h)

section Bottom
variable [Add α]
theorem botLeftMono [LE α] [AddLeftMono α] : AddLeftMono (WithBot α) :=
  ⟨fun x _ _ h=>botLeftMonoCore (fun a _ _ h=>CovariantClass.elim a h) x h⟩
theorem botRightMono [LE α] [AddRightMono α] : AddRightMono (WithBot α) :=
  ⟨fun z _ _ h=>botRightMonoCore (fun a _ _ h=>CovariantClass.elim (μ:=fun a b:α=>b+a) (r:=(·≤·)) a h) z h⟩
theorem botLeftReflectLT [LT α] [AddLeftReflectLT α] : AddLeftReflectLT (WithBot α) :=
  ⟨fun x _ _ h=>botLeftReflectLTCore (fun a _ _ h=>ContravariantClass.elim a h) x h⟩
theorem botRightReflectLT [LT α] [AddRightReflectLT α] : AddRightReflectLT (WithBot α) :=
  ⟨fun z _ _ h=>botRightReflectLTCore (fun a _ _ h=>ContravariantClass.elim (μ:=fun a b:α=>b+a) (r:=(·<·)) a h) z h⟩

theorem botCancellableOfPayload [LE α] {a:α} (ha:AddLECancellable a) :
    AddLECancellable (a:WithBot α) := by
  intro x y h
  obtain hx|⟨b,hx⟩ := caseTag cert x
  · subst x;exact WithBot.LE.bot_le _
  subst x
  obtain hy|⟨c,hy⟩ := caseTag cert y
  · subst y;cases h
  subst y
  cases h with
  | coe_le_coe h => exact WithBot.LE.coe_le_coe (ha h)
end Bottom

section Top
variable [Add α]
local instance dualAdd : Add αᵒᵈ := ‹Add α›
private theorem topLeftMonoNative [LE α] [AddLeftMono α] (x y z:WithTop α) (h:y≤z) : x+y≤x+z := by
  change WithBot.LE (α:=αᵒᵈ) z y at h
  change WithBot.LE (α:=αᵒᵈ) (plusCF x z) (plusCF x y)
  exact @botLeftMonoCore αᵒᵈ dualAdd (@OrderDual.instLE α ‹LE α›)
    (fun a _ _ h=>CovariantClass.elim (μ:=fun a b:α=>a+b) (r:=(·≤·)) (a:α) h) x z y h

private theorem topRightMonoNative [LE α] [AddRightMono α] (z x y:WithTop α) (h:x≤y) : x+z≤y+z := by
  change WithBot.LE (α:=αᵒᵈ) y x at h
  change WithBot.LE (α:=αᵒᵈ) (plusCF y z) (plusCF x z)
  exact @botRightMonoCore αᵒᵈ dualAdd (@OrderDual.instLE α ‹LE α›)
    (fun a _ _ h=>CovariantClass.elim (μ:=fun a b:α=>b+a) (r:=(·≤·)) (a:α) h) z y x h

private theorem topLeftReflectLTNative [LT α] [AddLeftReflectLT α] (x y z:WithTop α) (h:x+y<x+z) : y<z := by
  change WithBot.LT (α:=αᵒᵈ) (plusCF x z) (plusCF x y) at h
  change WithBot.LT (α:=αᵒᵈ) z y
  exact @botLeftReflectLTCore αᵒᵈ dualAdd (@OrderDual.instLT α ‹LT α›)
    (fun a _ _ h=>ContravariantClass.elim (μ:=fun a b:α=>a+b) (r:=(·<·)) (a:α) h) x z y h

private theorem topRightReflectLTNative [LT α] [AddRightReflectLT α] (z x y:WithTop α) (h:x+z<y+z) : x<y := by
  change WithBot.LT (α:=αᵒᵈ) (plusCF y z) (plusCF x z) at h
  change WithBot.LT (α:=αᵒᵈ) y x
  exact @botRightReflectLTCore αᵒᵈ dualAdd (@OrderDual.instLT α ‹LT α›)
    (fun a _ _ h=>ContravariantClass.elim (μ:=fun a b:α=>b+a) (r:=(·<·)) (a:α) h) z y x h

theorem topLeftMono [LE α] [AddLeftMono α] : AddLeftMono (WithTop α) :=
  ⟨topLeftMonoNative⟩
theorem topRightMono [LE α] [AddRightMono α] : AddRightMono (WithTop α) :=
  ⟨topRightMonoNative⟩
theorem topLeftReflectLT [LT α] [AddLeftReflectLT α] : AddLeftReflectLT (WithTop α) :=
  ⟨topLeftReflectLTNative⟩
theorem topRightReflectLT [LT α] [AddRightReflectLT α] : AddRightReflectLT (WithTop α) :=
  ⟨topRightReflectLTNative⟩

theorem topCancellableOfPayload [LE α] {a:α} (ha:AddLECancellable a) :
    AddLECancellable (a:WithTop α) := by
  intro x y h
  obtain hx|⟨b,hx⟩ := caseTag cert x
  · subst x
    obtain hy|⟨c,hy⟩ := caseTag cert y
    · subst y;exact WithBot.LE.bot_le none
    · subst y;cases h
  subst x
  obtain hy|⟨c,hy⟩ := caseTag cert y
  · subst y;exact WithBot.LE.bot_le _
  subst y
  cases h with
  | coe_le_coe h => exact WithBot.LE.coe_le_coe (ha h)
end Top

theorem mapAddCF [Add α] {F} [Add β] [FunLike F α β] [AddHomClass F α β]
    (f:F) (a b:Option α) :
    (plusCF a b).map f=plusCF (a.map f) (b.map f) := by
  obtain ha|⟨x,ha⟩ := caseTag cert a
  · subst a;rfl
  subst a
  obtain hb|⟨y,hb⟩ := caseTag cert b
  · subst b;rfl
  subst b;exact congrArg some (map_add f x y)
end Peanlib.CloudExtendedOrderInstances
