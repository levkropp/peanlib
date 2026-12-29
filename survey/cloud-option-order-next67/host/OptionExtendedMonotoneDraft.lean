-- Source-only next family: finite optional order transport using actual
-- PA tag case classification, with all original supplied orders/maps.
import OptionExtendedLastRepairs
namespace Peanlib.CloudExtendedMonotone
open Peanlib.CloudExtendedScalar Peanlib.OptionBasicExact
universe u v
variable {α:Type u} {β:Type v}
set_option maxHeartbeats 0

private theorem someLEsome [LE α] {a b:α} :
    WithBot.LE (some a) (some b) ↔ a≤b :=
  ⟨fun h=>by cases h with | coe_le_coe h=>exact h,WithBot.LE.coe_le_coe⟩

private theorem someLTsome [LT α] {a b:α} :
    WithBot.LT (some a) (some b) ↔ a<b :=
  ⟨fun h=>by cases h with | coe_lt_coe h=>exact h,WithBot.LT.coe_lt_coe⟩

section Preorder
variable [Preorder α] [Preorder β]

theorem botMonotoneIff {f:Option α→β} :
    (∀ ⦃x y:Option α⦄, WithBot.LE x y→f x≤f y) ↔
    Monotone (fun a:α=>f (some a)) ∧ ∀ a:α,f none≤f (some a) := by
  constructor
  · intro h
    exact ⟨fun _ _ ab=>h (WithBot.LE.coe_le_coe ab),fun a=>h (WithBot.LE.bot_le (some a))⟩
  · intro h x y e
    obtain he|⟨a,he⟩ := caseTag cert x
    · subst x
      obtain hy|⟨b,hy⟩ := caseTag cert y
      · subst y;exact le_rfl
      · subst y;exact h.2 b
    subst x
    obtain hy|⟨b,hy⟩ := caseTag cert y
    · subst y;cases e
    subst y
    exact h.1 (someLEsome.mp e)

theorem topMonotoneIff {f:Option α→β} :
    (∀ ⦃x y:Option α⦄, WithBot.LE (α:=αᵒᵈ) y x→f x≤f y) ↔
    Monotone (fun a:α=>f (some a)) ∧ ∀ a:α,f (some a)≤f none := by
  constructor
  · intro h
    exact ⟨fun _ _ ab=>h (WithBot.LE.coe_le_coe ab),fun a=>h (WithBot.LE.bot_le (α:=αᵒᵈ) (some a))⟩
  · intro h x y e
    obtain he|⟨a,he⟩ := caseTag cert x
    · subst x
      obtain hy|⟨b,hy⟩ := caseTag cert y
      · subst y;exact le_rfl
      · subst y;cases e
    subst x
    obtain hy|⟨b,hy⟩ := caseTag cert y
    · subst y;exact h.2 a
    subst y
    exact h.1 ((someLEsome (α:=αᵒᵈ)).mp e)

theorem botStrictIff {f:Option α→β} :
    (∀ ⦃x y:Option α⦄, WithBot.LT x y→f x<f y) ↔
    StrictMono (fun a:α=>f (some a)) ∧ ∀ a:α,f none<f (some a) := by
  constructor
  · intro h
    exact ⟨fun _ _ ab=>h (WithBot.LT.coe_lt_coe ab),fun a=>h (WithBot.LT.bot_lt a)⟩
  · intro h x y e
    obtain he|⟨a,he⟩ := caseTag cert x
    · subst x
      obtain hy|⟨b,hy⟩ := caseTag cert y
      · subst y;cases e
      · subst y;exact h.2 b
    subst x
    obtain hy|⟨b,hy⟩ := caseTag cert y
    · subst y;cases e
    subst y
    exact h.1 (someLTsome.mp e)

theorem topStrictIff {f:Option α→β} :
    (∀ ⦃x y:Option α⦄, WithBot.LT (α:=αᵒᵈ) y x→f x<f y) ↔
    StrictMono (fun a:α=>f (some a)) ∧ ∀ a:α,f (some a)<f none := by
  constructor
  · intro h
    exact ⟨fun _ _ ab=>h (WithBot.LT.coe_lt_coe ab),fun a=>h (WithBot.LT.bot_lt (α:=αᵒᵈ) a)⟩
  · intro h x y e
    obtain he|⟨a,he⟩ := caseTag cert x
    · subst x;cases e
    subst x
    obtain hy|⟨b,hy⟩ := caseTag cert y
    · subst y;exact h.2 a
    subst y
    exact h.1 ((someLTsome (α:=αᵒᵈ)).mp e)

theorem botStrictAntiIff {f:Option α→β} :
    (∀ ⦃x y:Option α⦄, WithBot.LT x y→f y<f x) ↔
    StrictAnti (fun a:α=>f (some a)) ∧ ∀ a:α,f (some a)<f none :=
  @botStrictIff α βᵒᵈ _ _ f

theorem topStrictAntiIff {f:Option α→β} :
    (∀ ⦃x y:Option α⦄, WithBot.LT (α:=αᵒᵈ) y x→f y<f x) ↔
    StrictAnti (fun a:α=>f (some a)) ∧ ∀ a:α,f none<f (some a) :=
  @topStrictIff α βᵒᵈ _ _ f

theorem botMapMonoIff {f:α→β} :
    (∀ ⦃x y:Option α⦄, WithBot.LE x y→WithBot.LE (x.map f) (y.map f)) ↔ Monotone f := by
  constructor
  · intro h a b ab
    exact someLEsome.mp (h (WithBot.LE.coe_le_coe ab))
  · intro h x y e
    obtain hx|⟨a,hx⟩ := caseTag cert x
    · subst x;exact WithBot.LE.bot_le _
    subst x
    obtain hy|⟨b,hy⟩ := caseTag cert y
    · subst y;cases e
    subst y;exact WithBot.LE.coe_le_coe (h (someLEsome.mp e))

theorem topMapMonoIff {f:α→β} :
    (∀ ⦃x y:Option α⦄, WithBot.LE (α:=αᵒᵈ) y x→
      WithBot.LE (α:=βᵒᵈ) (y.map f) (x.map f)) ↔ Monotone f := by
  constructor
  · intro h a b ab
    exact (someLEsome (α:=βᵒᵈ)).mp (h (WithBot.LE.coe_le_coe ab))
  · intro h x y e
    obtain hx|⟨a,hx⟩ := caseTag cert x
    · subst x
      obtain hy|⟨b,hy⟩ := caseTag cert y
      · subst y;exact WithBot.LE.bot_le _
      · subst y;cases e
    subst x
    obtain hy|⟨b,hy⟩ := caseTag cert y
    · subst y;exact WithBot.LE.bot_le _
    subst y;exact WithBot.LE.coe_le_coe (h ((someLEsome (α:=αᵒᵈ)).mp e))

theorem botMapStrictIff {f:α→β} :
    (∀ ⦃x y:Option α⦄, WithBot.LT x y→WithBot.LT (x.map f) (y.map f)) ↔ StrictMono f := by
  constructor
  · intro h a b ab
    exact someLTsome.mp (h (WithBot.LT.coe_lt_coe ab))
  · intro h x y e
    obtain hx|⟨a,hx⟩ := caseTag cert x
    · subst x
      obtain hy|⟨b,hy⟩ := caseTag cert y
      · subst y;cases e
      · subst y;exact WithBot.LT.bot_lt (f b)
    subst x
    obtain hy|⟨b,hy⟩ := caseTag cert y
    · subst y;cases e
    subst y;exact WithBot.LT.coe_lt_coe (h (someLTsome.mp e))

theorem topMapStrictIff {f:α→β} :
    (∀ ⦃x y:Option α⦄, WithBot.LT (α:=αᵒᵈ) y x→
      WithBot.LT (α:=βᵒᵈ) (y.map f) (x.map f)) ↔ StrictMono f := by
  constructor
  · intro h a b ab
    exact (someLTsome (α:=βᵒᵈ)).mp (h (WithBot.LT.coe_lt_coe ab))
  · intro h x y e
    obtain hx|⟨a,hx⟩ := caseTag cert x
    · subst x;cases e
    subst x
    obtain hy|⟨b,hy⟩ := caseTag cert y
    · subst y;exact WithBot.LT.bot_lt (α:=βᵒᵈ) (f a)
    subst y;exact WithBot.LT.coe_lt_coe (h ((someLTsome (α:=αᵒᵈ)).mp e))

theorem botMapMono {f:α→β} (hf:Monotone f) :
    ∀ ⦃x y:Option α⦄, WithBot.LE x y→WithBot.LE (x.map f) (y.map f) :=
  botMapMonoIff.mpr hf

theorem topMapMono {f:α→β} (hf:Monotone f) :
    ∀ ⦃x y:Option α⦄, WithBot.LE (α:=αᵒᵈ) y x→WithBot.LE (α:=βᵒᵈ) (y.map f) (x.map f) :=
  topMapMonoIff.mpr hf

theorem botMapStrict {f:α→β} (hf:StrictMono f) :
    ∀ ⦃x y:Option α⦄, WithBot.LT x y→WithBot.LT (x.map f) (y.map f) :=
  botMapStrictIff.mpr hf

theorem topMapStrict {f:α→β} (hf:StrictMono f) :
    ∀ ⦃x y:Option α⦄, WithBot.LT (α:=αᵒᵈ) y x→WithBot.LT (α:=βᵒᵈ) (y.map f) (x.map f) :=
  topMapStrictIff.mpr hf

theorem botMapLEIff {x y:Option α} (f:α→β)
    (mono_iff:∀ {a b:α}, f a≤f b↔a≤b) :
    WithBot.LE (x.map f) (y.map f) ↔ WithBot.LE x y := by
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x;exact ⟨fun _=>WithBot.LE.bot_le _,fun _=>WithBot.LE.bot_le _⟩
  subst x
  obtain hy|⟨b,hy⟩ := caseTag cert y
  · subst y;constructor <;> intro h <;> cases h
  subst y
  exact someLEsome.trans (mono_iff.trans someLEsome.symm)

theorem topMapLEIff {x y:Option α} (f:α→β)
    (mono_iff:∀ {a b:α}, f a≤f b↔a≤b) :
    WithBot.LE (α:=βᵒᵈ) (y.map f) (x.map f) ↔ WithBot.LE (α:=αᵒᵈ) y x :=
  @botMapLEIff αᵒᵈ βᵒᵈ _ _ y x f (fun {_ _}=>mono_iff)
end Preorder
end Peanlib.CloudExtendedMonotone
