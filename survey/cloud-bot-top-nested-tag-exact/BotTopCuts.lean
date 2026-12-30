import OptionBasicExact
import Replay
import Mathlib.Order.WithBotTop
namespace Peanlib.CloudBotTopCuts
open Peanlib.OptionBasicExact
universe u
variable {A:Type u}
private abbrev cert : Cert := Replay.exportedNegative
private theorem tag3 (x:Option (Option A)) : x=none∨x=some none∨∃a:A,x=some (some a) := by
  obtain h|⟨o,h⟩:=caseTag cert x
  · exact Or.inl h
  · obtain e|⟨a,e⟩:=caseTag cert o
    · subst o;exact Or.inr (Or.inl h)
    · subst o;exact Or.inr (Or.inr ⟨a,h⟩)
private theorem payloadUnique {x:Option (Option A)} {a b:A} (h:x=some (some a)) (k:x=some (some b)) : a=b := by
  obtain e|e|⟨v,e⟩:=tag3 x
  · rw [e] at h;cases h
  · rw [e] at h;cases h
  · rw [e] at h k;cases h;cases k;rfl
theorem coeInj : Function.Injective (fun a:A=>some (some a)) := by
  intro a b h;exact payloadUnique rfl h
theorem coeNeBot (a:A) : some (some a)≠(none:Option (Option A)) := by
  intro h
  obtain e|e|⟨v,e⟩:=tag3 (some (some a))
  · cases e
  · cases e
  · rw [e] at h;cases h
theorem coeNeTop (a:A) : some (some a)≠(some none:Option (Option A)) := by
  intro h
  obtain e|e|⟨v,e⟩:=tag3 (some (some a))
  · cases e
  · cases e
  · rw [e] at h;cases h
theorem topNeBot : (some none:Option (Option A))≠none := by
  intro h
  obtain e|e|⟨v,e⟩:=tag3 (some none:Option (Option A))
  · cases e
  · cases h
  · cases e
section
variable [LE A] {a b:A}
private def topLE (x y:Option A) : Prop := WithBot.LE (α:=Aᵒᵈ) y x
local instance (priority:=3000) liftedLE : LE (Option A) := ⟨topLE⟩
private theorem nativeTopLe : topLE (some a) (some b)↔a≤b :=
  ⟨fun h=>by cases h with | coe_le_coe e=>exact e,fun h=>@WithBot.LE.coe_le_coe (Aᵒᵈ) _ b a h⟩
theorem coeLe : WithBot.LE (some (some a)) (some (some b))↔a≤b := by
  constructor
  · intro h
    obtain e|e|⟨v,e⟩:=tag3 (some (some a))
    · cases e
    · cases e
    · cases e
      cases h with | coe_le_coe h=>exact nativeTopLe.mp h
  · intro h
    obtain e|e|⟨v,e⟩:=tag3 (some (some b))
    · cases e
    · cases e
    · cases e;exact WithBot.LE.coe_le_coe (nativeTopLe.mpr h)
end
section
variable [LT A] {a b:A}
private def topLT (x y:Option A) : Prop := WithBot.LT (α:=Aᵒᵈ) y x
local instance (priority:=3000) liftedLT : LT (Option A) := ⟨topLT⟩
private theorem nativeTopLt : topLT (some a) (some b)↔a<b :=
  ⟨fun h=>by cases h with | coe_lt_coe e=>exact e,fun h=>@WithBot.LT.coe_lt_coe (Aᵒᵈ) _ b a h⟩
theorem coeLt : WithBot.LT (some (some a)) (some (some b))↔a<b := by
  constructor
  · intro h
    obtain e|e|⟨v,e⟩:=tag3 (some (some a))
    · cases e
    · cases e
    · cases e
      cases h with | coe_lt_coe h=>exact nativeTopLt.mp h
  · intro h
    obtain e|e|⟨v,e⟩:=tag3 (some (some b))
    · cases e
    · cases e
    · cases e;exact WithBot.LT.coe_lt_coe (nativeTopLt.mpr h)
end
end Peanlib.CloudBotTopCuts
