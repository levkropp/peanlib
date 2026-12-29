-- Preserve the exact original Mathlib binder order and dual orientation.
import OptionExtendedMonotoneDraft
import OptionExtendedOrderInstancesDraft
import OptionExtendedQuantifierDraft
import OptionExtendedPayloadOrderDraft
namespace Peanlib.CloudExtendedBinderRepairs
open Peanlib.CloudExtendedMonotone Peanlib.CloudExtendedOrderInstances Peanlib.CloudExtendedQuantifier Peanlib.CloudExtendedPayloadOrder
universe u v
variable {α:Type u} {β:Type v}
set_option maxHeartbeats 0

theorem topMapLEIffExact [Preorder α] [Preorder β] {x y:Option α} (f:α→β)
    (h:∀ {a b:α}, f b≤f a↔b≤a) :
    WithBot.LE (α:=βᵒᵈ) (x.map f) (y.map f) ↔ WithBot.LE (α:=αᵒᵈ) x y :=
  topMapLEIff (x:=y) (y:=x) f (fun {a b}=>h (a:=b) (b:=a))

theorem botCancellableExact [Add α] {a:α} [LE α] (h:AddLECancellable a) :
    AddLECancellable (a:WithBot α) := botCancellableOfPayload h

theorem topCancellableExact [Add α] {a:α} [LE α] (h:AddLECancellable a) :
    AddLECancellable (a:WithTop α) := topCancellableOfPayload h

theorem botForallColeLEExact [Preorder α] {x y:Option α} [NoBotOrder α] :
    (∀ a:α,WithBot.LE (some a) x→WithBot.LE (some a) y) ↔ WithBot.LE x y :=
  botForallColeLEIff

theorem botEqForallColeLEExact [PartialOrder α] {x y:Option α} [NoBotOrder α]
    (h:∀ a:α,WithBot.LE (some a) x↔WithBot.LE (some a) y) : x=y :=
  botEqForallColeLEIff h

theorem botMaxExact {a:α} [LE α] (h:IsMax a) : @IsMax (Option α) ⟨WithBot.LE⟩ (some a) :=
  botMax h
theorem topMinExact {a:α} [LE α] (h:IsMin a) :
    @IsMin (Option α) ⟨fun x y=>WithBot.LE (α:=αᵒᵈ) y x⟩ (some a) := topMin h

theorem botDefaultMonoExact {a:α} [LE α] {x y:Option α} (hx:x≠none) (h:WithBot.LE x y) :
    x.getD a≤y.getD a := botDefaultMono hx h

theorem topDefaultMonoExact {a:α} [LE α] {x y:Option α} (hx:x≠none)
    (h:WithBot.LE (α:=αᵒᵈ) x y) : y.getD a≤x.getD a :=
  topDefaultMono (x:=y) (y:=x) hx h

theorem botLEDefaultIffExact {a b:α} [LE α] {x:Option α} (hx:x≠none) :
    b≤x.getD a ↔ WithBot.LE (some b) x := botLEDefaultIff hx

theorem botDefaultLEIffExact {a b:α} [LE α] {x:Option α} (hx:x=none→a≤b) :
    x.getD a≤b ↔ WithBot.LE x (some b) := botDefaultLEIff hx

theorem botLTDefaultIffExact {a b:α} [LT α] {x:Option α} (hx:x≠none) :
    b<x.getD a ↔ WithBot.LT (some b) x := botLTDefaultIff hx

theorem botDefaultLTIffExact {a b:α} [LT α] {x:Option α} (hx:x=none→a<b) :
    x.getD a<b ↔ WithBot.LT x (some b) := botDefaultLTIff hx

theorem botLEDefaultExact [PartialOrder α] {y:Option α} {a b:α} (hy:WithBot.LE (some b) y) :
    b≤y.getD a := botLEDefault hy

theorem topLTIffExistsColeExact [LT α] {x y:Option α} :
    WithBot.LT (α:=αᵒᵈ) x y ↔ ∃ b:α,y=some b ∧ WithBot.LT (α:=αᵒᵈ) x (some b) :=
  topLTIffExistsCole (x:=y) (y:=x)
end Peanlib.CloudExtendedBinderRepairs
