-- Source-only native Option order observation. Actual PA finite tag
-- classification extracts outer constructors; arbitrary payload relations
-- remain supplied hypotheses.
import OptionExtendedObserversDraft
namespace Peanlib.CloudExtendedRelation
open Peanlib.CloudExtendedScalar Peanlib.OptionBasicExact Peanlib.CloudExtendedObservers
universe u
variable {α : Type u}
set_option maxHeartbeats 0

section LE
variable [LE α]
private theorem someLEsome {a b:α} :
    WithBot.LE (some a) (some b) ↔ a≤b :=
  ⟨fun h=>by cases h with | coe_le_coe h=>exact h,WithBot.LE.coe_le_coe⟩

theorem botLEIffForall {x y:Option α} :
    WithBot.LE x y ↔ ∀ a:α,x=some a→∃ b:α,y=some b∧a≤b := by
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x
    exact ⟨fun _ _ e=>False.elim (by exact nomatch e),fun _=>WithBot.LE.bot_le y⟩
  subst x
  obtain hy|⟨b,hy⟩ := caseTag cert y
  · subst y
    constructor
    · intro h; cases h
    · intro h
      obtain ⟨_,e,_⟩ := h a rfl
      exact False.elim (by exact nomatch e)
  subst y
  constructor
  · intro h c hc
    cases Option.some.inj hc
    exact ⟨b,rfl,someLEsome.mp h⟩
  · intro h
    obtain ⟨c,e,hc⟩ := h a rfl
    cases Option.some.inj e
    exact someLEsome.mpr hc

theorem topLEIffForall {x y:Option α} :
    WithBot.LE (α:=αᵒᵈ) y x ↔ ∀ b:α,y=some b→∃ a:α,x=some a∧a≤b :=
  @botLEIffForall αᵒᵈ _ y x

theorem botLEDef {x y:Option α} :
    WithBot.LE x y ↔ x=none ∨ ∃ a b:α,a≤b∧x=some a∧y=some b := by
  constructor
  · intro h
    obtain hx|⟨a,hx⟩ := caseTag cert x
    · exact Or.inl hx
    · obtain ⟨b,hy,hab⟩ := botLEIffForall.mp h a hx
      exact Or.inr ⟨a,b,hab,hx,hy⟩
  · intro h
    exact h.elim (fun e=>e.symm ▸ WithBot.LE.bot_le y)
      (fun ⟨a,b,ab,hx,hy⟩=>by subst x;subst y;exact someLEsome.mpr ab)

theorem topLEDefPrime {x y:Option α} :
    WithBot.LE (α:=αᵒᵈ) y x ↔ y=none ∨ ∃ b a:α,a≤b∧y=some b∧x=some a :=
  @botLEDef αᵒᵈ _ y x

theorem topLEDef {x y:Option α} :
    WithBot.LE (α:=αᵒᵈ) y x ↔ y=none ∨ ∃ a b:α,a≤b∧x=some a∧y=some b :=
  ⟨fun h=>(topLEDefPrime.mp h).elim Or.inl (fun ⟨b,a,hb,hy,hx⟩=>Or.inr ⟨a,b,hb,hx,hy⟩),
   fun h=>topLEDefPrime.mpr (h.elim Or.inl (fun ⟨a,b,hb,hx,hy⟩=>Or.inr ⟨b,a,hb,hy,hx⟩))⟩

theorem botLESomeIff {a:α} {x:Option α} :
    WithBot.LE (some a) x ↔ ∃ b:α,x=some b∧a≤b :=
  ⟨fun h=>botLEIffForall.mp h a rfl,fun ⟨b,e,ab⟩=>by subst x;exact someLEsome.mpr ab⟩

theorem topSomeLEIff {a:α} {x:Option α} :
    WithBot.LE (α:=αᵒᵈ) (some a) x ↔ ∃ b:α,x=some b∧b≤a :=
  @botLESomeIff αᵒᵈ _ a x

theorem botSomeLEIff {b:α} {x:Option α} :
    WithBot.LE x (some b) ↔ ∀ a:α,x=some a→a≤b := by
  constructor
  · intro h a e
    obtain ⟨c,hc,ac⟩ := botLEIffForall.mp h a e
    cases Option.some.inj hc;exact ac
  · intro h
    apply botLEIffForall.mpr
    intro a e;exact ⟨b,rfl,h a e⟩

theorem topLESomeIff {b:α} {x:Option α} :
    WithBot.LE (α:=αᵒᵈ) x (some b) ↔ ∀ a:α,x=some a→b≤a :=
  @botSomeLEIff αᵒᵈ _ b x

theorem botLENoneIff : ∀ {x:Option α}, WithBot.LE x none ↔ x=none := by
  intro x
  constructor
  · intro h; obtain hx|⟨a,hx⟩ := caseTag cert x
    · exact hx
    · subst x;cases h
  · intro h;subst x;exact WithBot.LE.bot_le none

theorem topNoneLEIff : ∀ {x:Option α}, WithBot.LE (α:=αᵒᵈ) x none ↔ x=none :=
  @botLENoneIff αᵒᵈ _

theorem botLEGetIff {a:α} {x:Option α} (hx:x≠none) :
    a≤getCF x hx ↔ WithBot.LE (some a) x := by
  obtain ⟨b,e⟩ := neNoneExists.mp hx
  subst x
  exact someLEsome.symm

theorem botGetLEIff {a:α} {x:Option α} (hx:x≠none) :
    getCF x hx≤a ↔ WithBot.LE x (some a) := by
  obtain ⟨b,e⟩ := neNoneExists.mp hx
  subst x
  exact someLEsome.symm

theorem topGetLEIff {a:α} {x:Option α} (hx:x≠none) :
    getCF x hx≤a ↔ WithBot.LE (α:=αᵒᵈ) (some a) x :=
  @botLEGetIff αᵒᵈ _ a x hx

theorem topLEGetIff {a:α} {x:Option α} (hx:x≠none) :
    a≤getCF x hx ↔ WithBot.LE (α:=αᵒᵈ) x (some a) :=
  @botGetLEIff αᵒᵈ _ a x hx

theorem botGetLEGet {x y:Option α} (hx:x≠none) (hy:y≠none) :
    getCF x hx≤getCF y hy ↔ WithBot.LE x y := by
  obtain ⟨a,e⟩ := neNoneExists.mp hx
  obtain ⟨b,f⟩ := neNoneExists.mp hy
  subst x;subst y;exact someLEsome.symm

theorem topGetLEGet {x y:Option α} (hx:x≠none) (hy:y≠none) :
    getCF x hx≤getCF y hy ↔ WithBot.LE (α:=αᵒᵈ) y x :=
  @botGetLEGet αᵒᵈ _ y x hy hx
end LE

section LT
variable [LT α]
private theorem someLTsome {a b:α} :
    WithBot.LT (some a) (some b) ↔ a<b :=
  ⟨fun h=>by cases h with | coe_lt_coe h=>exact h,WithBot.LT.coe_lt_coe⟩

theorem botLTIffExists {x y:Option α} :
    WithBot.LT x y ↔ ∃ b:α,y=some b ∧ ∀ a:α,x=some a→a<b := by
  obtain hy|⟨b,hy⟩ := caseTag cert y
  · subst y
    constructor
    · intro h; cases h
    · intro ⟨_,h,_⟩; exact False.elim (by exact nomatch h)
  subst y
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x
    exact ⟨fun _=>⟨b,rfl,fun _ e=>False.elim (by exact nomatch e)⟩,
      fun _=>WithBot.LT.bot_lt b⟩
  subst x
  constructor
  · intro h
    refine ⟨b,rfl,?_⟩
    intro c e;cases Option.some.inj e;exact someLTsome.mp h
  · intro ⟨c,e,h⟩
    cases Option.some.inj e
    exact someLTsome.mpr (h a rfl)

theorem topLTIffExists {x y:Option α} :
    WithBot.LT (α:=αᵒᵈ) y x ↔ ∃ a:α,x=some a ∧ ∀ b:α,y=some b→a<b :=
  @botLTIffExists αᵒᵈ _ y x

theorem botNoneLTIff {x:Option α} :
    WithBot.LT none x ↔ x≠none := by
  obtain h|⟨a,h⟩ := caseTag cert x
  · subst x
    constructor
    · intro h; cases h
    · intro h; exact False.elim (h rfl)
  · subst x
    constructor
    · intro _ e; exact nomatch e
    · intro _; exact WithBot.LT.bot_lt a

theorem topLTNoneIff {x:Option α} :
    WithBot.LT (α:=αᵒᵈ) none x ↔ x≠none :=
  @botNoneLTIff αᵒᵈ _ x

theorem botLTGetIff {a:α} {x:Option α} (hx:x≠none) :
    a<getCF x hx ↔ WithBot.LT (some a) x := by
  obtain ⟨b,e⟩ := neNoneExists.mp hx
  subst x;exact someLTsome.symm

theorem botGetLTIff {b:α} {x:Option α} (hx:x≠none) :
    getCF x hx<b ↔ WithBot.LT x (some b) := by
  obtain ⟨a,e⟩ := neNoneExists.mp hx
  subst x;exact someLTsome.symm

theorem topGetLTIff {a:α} {x:Option α} (hx:x≠none) :
    getCF x hx<a ↔ WithBot.LT (α:=αᵒᵈ) (some a) x :=
  @botLTGetIff αᵒᵈ _ a x hx

theorem topLTGetIff {a:α} {x:Option α} (hx:x≠none) :
    a<getCF x hx ↔ WithBot.LT (α:=αᵒᵈ) x (some a) :=
  @botGetLTIff αᵒᵈ _ a x hx

theorem botGetLTGet {x y:Option α} (hx:x≠none) (hy:y≠none) :
    getCF x hx<getCF y hy ↔ WithBot.LT x y := by
  obtain ⟨a,e⟩ := neNoneExists.mp hx
  obtain ⟨b,f⟩ := neNoneExists.mp hy
  subst x;subst y;exact someLTsome.symm

theorem topGetLTGet {x y:Option α} (hx:x≠none) (hy:y≠none) :
    getCF x hx<getCF y hy ↔ WithBot.LT (α:=αᵒᵈ) y x :=
  @botGetLTGet αᵒᵈ _ y x hy hx
end LT
end Peanlib.CloudExtendedRelation
