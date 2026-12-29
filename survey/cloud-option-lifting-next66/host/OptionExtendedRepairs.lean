-- Exact binder-order and native order projections discovered by independent
-- source type audits; keep the original complete propositions.
import OptionExtendedCancelDraft
namespace Peanlib.CloudExtendedRepairs
open Peanlib.CloudExtendedScalar Peanlib.CloudExtendedOrder
open Peanlib.CloudExtendedObservers Peanlib.CloudExtendedRelation
universe u v

theorem mapEqOneFixed {β:Type u} {α:Type v} {f:α→β} {v:Option α} [One β] :
    v.map f=some 1 ↔ ∃ a,v=some a∧f a=1 := mapEqOne

theorem oneEqMapFixed {β:Type u} {α:Type v} {f:α→β} {v:Option α} [One β] :
    some 1=v.map f ↔ ∃ a,v=some a∧f a=1 := oneEqMap

theorem mapEqZeroFixed {β:Type u} {α:Type v} {f:α→β} {v:Option α} [Zero β] :
    v.map f=some 0 ↔ ∃ a,v=some a∧f a=0 := mapEqZero

theorem zeroEqMapFixed {β:Type u} {α:Type v} {f:α→β} {v:Option α} [Zero β] :
    some 0=v.map f ↔ ∃ a,v=some a∧f a=0 := zeroEqMap

variable {α:Type u}

theorem botGetLEFixed {a:α} [LE α] {x:Option α} (hx:x≠none) :
    getCF x hx≤a ↔ WithBot.LE x (some a) :=
  botGetLEIff hx

theorem botLEGetFixed {a:α} [LE α] {x:Option α} (hx:x≠none) :
    a≤getCF x hx ↔ WithBot.LE (some a) x :=
  botLEGetIff hx

theorem botGetLTFixed {a:α} [LT α] {x:Option α} (hx:x≠none) :
    getCF x hx<a ↔ WithBot.LT x (some a) :=
  botGetLTIff hx

theorem botLTGetFixed {a:α} [LT α] {x:Option α} (hx:x≠none) :
    a<getCF x hx ↔ WithBot.LT (some a) x :=
  botLTGetIff hx

theorem topCancellableIffCF [Add α] {x:Option α} [Nonempty α] [Preorder α] [AddLeftReflectLE α] :
    (∀ ⦃b c:Option α⦄, WithBot.LE (α:=αᵒᵈ) (@plusCF α _ x c) (@plusCF α _ x b) →
      WithBot.LE (α:=αᵒᵈ) c b) ↔ x≠none := by
  constructor
  · intro h hx
    subst x
    obtain ⟨a⟩ := (inferInstance:Nonempty α)
    have bad := @h none (some a) (show WithBot.LE (α:=αᵒᵈ) none none from WithBot.LE.bot_le none)
    cases bad
  · intro h b c e
    exact topLEReflectLeft (x:=x) (y:=b) (z:=c) h e

theorem botCancellableIffCF [Add α] {x:Option α} [Nonempty α] [Preorder α] [AddLeftReflectLE α] :
    (∀ ⦃b c:Option α⦄, WithBot.LE (plusCF x b) (plusCF x c) →
      WithBot.LE b c) ↔ x≠none := by
  constructor
  · intro h hx
    subst x
    obtain ⟨a⟩ := (inferInstance:Nonempty α)
    have bad := @h (some a) none (show WithBot.LE none none from WithBot.LE.bot_le none)
    cases bad
  · intro h b c e
    exact botLEReflectLeft (x:=x) (y:=b) (z:=c) h e

theorem topCancellableLTCF [Add α] {x:Option α} [Preorder α] [AddLeftReflectLE α]
    (hx:WithBot.LT (α:=αᵒᵈ) none x) :
    ∀ ⦃b c:Option α⦄, WithBot.LE (α:=αᵒᵈ) (@plusCF α _ x c) (@plusCF α _ x b) →
      WithBot.LE (α:=αᵒᵈ) c b := by
  intro b c e
  exact topLEReflectLeft (x:=x) (y:=b) (z:=c) (topLTNoneIff.mp hx) e
theorem botLESomeFixed {a:α} [LE α] {x:Option α} :
    WithBot.LE (some a) x ↔ ∃ b:α,x=some b ∧ a≤b :=
  botLESomeIff

theorem topLEIffForallFixed [LE α] {x y:Option α} :
    WithBot.LE (α:=αᵒᵈ) x y ↔ ∀ a:α,x=some a→∃ b:α,y=some b∧b≤a :=
  topLEIffForall (x:=y) (y:=x)

theorem topLTIffExistsFixed [LT α] {x y:Option α} :
    WithBot.LT (α:=αᵒᵈ) x y ↔ ∃ b:α,y=some b∧∀ a:α,x=some a→b<a :=
  topLTIffExists (x:=y) (y:=x)
end Peanlib.CloudExtendedRepairs
