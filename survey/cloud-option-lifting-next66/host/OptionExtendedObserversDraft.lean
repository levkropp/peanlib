-- Finite native Option observations with actual PA binary classification.
import OptionExtendedScalarDraft
namespace Peanlib.CloudExtendedObservers
open Peanlib.CloudExtendedScalar Peanlib.OptionBasicExact
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
set_option maxHeartbeats 0

def getDCF (d : α) (x : Option α) : α := x.elim d id
def getCF : ∀ x : Option α, x≠none → α
  | none,h => False.elim (h rfl)
  | some a,_ => a

theorem forallCases {p : Option α→Prop} :
    (∀ x,p x) ↔ p none ∧ ∀ a:α,p (some a) := by
  constructor
  · intro h; exact ⟨h _,fun a=>h _⟩
  · intro h x
    obtain he|⟨a,he⟩ := caseTag cert x
    · exact he.symm ▸ h.1
    · exact he.symm ▸ h.2 a

theorem existsCases {p : Option α→Prop} :
    (∃ x,p x) ↔ p none ∨ ∃ a:α,p (some a) := by
  constructor
  · intro ⟨x,h⟩
    obtain he|⟨a,he⟩ := caseTag cert x
    · exact Or.inl (he ▸ h)
    · exact Or.inr ⟨a,he ▸ h⟩
  · intro h
    exact h.elim (fun h=>⟨none,h⟩) (fun ⟨a,h⟩=>⟨some a,h⟩)

theorem neNoneExists {x : Option α} :
    x≠none ↔ ∃ a:α,some a=x := by
  constructor
  · intro h
    obtain he|⟨a,he⟩ := caseTag cert x
    · exact False.elim (h he)
    · exact ⟨a,he.symm⟩
  · intro ⟨a,he⟩ h
    have e : some a=none := he.trans h
    exact nomatch e

theorem noneIffForallNe {x : Option α} :
    x=none ↔ ∀ a:α,some a≠x := by
  constructor
  · intro h a he
    have e := he.trans h
    exact nomatch e
  · intro h
    obtain e|⟨a,e⟩ := caseTag cert x
    · exact e
    · exact False.elim (h a e.symm)

theorem forallNe {p : Option α→Prop} :
    (∀ x≠none,p x) ↔ ∀ a:α,p (some a) := by
  constructor
  · intro h a; exact h _ (fun e=>by exact nomatch e)
  · intro h x hx
    obtain ⟨a,e⟩ := neNoneExists.mp hx
    exact e ▸ h a

theorem existsNe {p : Option α→Prop} :
    (∃ x≠none,p x) ↔ ∃ a:α,p (some a) := by
  constructor
  · intro ⟨x,hx,h⟩
    obtain ⟨a,e⟩ := neNoneExists.mp hx
    exact ⟨a,e.symm ▸ h⟩
  · intro ⟨a,h⟩
    have non : (some a:Option α)≠none := fun e=>by exact nomatch e
    exact ⟨some a,non,h⟩

theorem getDEqIff {d y:α} {x:Option α} :
    getDCF d x=y ↔ x=some y ∨ x=none ∧ y=d := by
  obtain h|⟨a,h⟩ := caseTag cert x
  · subst x
    exact ⟨fun e=>Or.inr ⟨rfl,e.symm⟩,
      fun e=>e.elim (fun h=>False.elim (by exact nomatch h)) (fun h=>h.2.symm)⟩
  · subst x
    exact ⟨fun e=>Or.inl (congrArg some e),
      fun e=>e.elim Option.some.inj (fun h=>False.elim (by exact nomatch h.1))⟩

theorem getDEqSelf {d:α} {x:Option α} :
    getDCF d x=d ↔ x=some d ∨ x=none :=
  ⟨fun h=>(getDEqIff.mp h).elim Or.inl (fun h=>Or.inr h.1),
   fun h=>getDEqIff.mpr (h.elim Or.inl (fun e=>Or.inr ⟨e,rfl⟩))⟩

theorem getDEqGetD {d:α} {x y:Option α} :
    getDCF d x=getDCF d y ↔ x=y ∨ x=some d ∧ y=none ∨ x=none ∧ y=some d := by
  obtain e|⟨b,e⟩ := caseTag cert y
  · subst y
    exact ⟨fun h=>(getDEqSelf.mp h).elim (fun ex=>Or.inr (Or.inl ⟨ex,rfl⟩)) Or.inl,
      fun h=>getDEqSelf.mpr (h.elim Or.inr (fun h=>h.elim (fun h=>Or.inl h.1)
        (fun h=>False.elim (by exact nomatch h.2))))⟩
  · subst y
    constructor
    · intro h
      exact (getDEqIff.mp h).elim Or.inl (fun h=>Or.inr (Or.inr ⟨h.1,congrArg some h.2⟩))
    · intro h
      exact getDEqIff.mpr (h.elim Or.inl (fun h=>h.elim
        (fun h=>False.elim (by exact nomatch h.2))
        (fun h=>Or.inr ⟨h.1,Option.some.inj h.2⟩)))

theorem coeGetCF : ∀ (x:Option α) (hx:x≠none), some (getCF x hx)=x := by
  intro x hx
  obtain he|⟨a,he⟩ := caseTag cert x
  · exact False.elim (hx he)
  · subst x; rfl

theorem getEqIff {a:Option α} {b:α} (h:a≠none) :
    getCF a h=b ↔ a=some b :=
  ⟨fun he=>(coeGetCF a h).symm.trans (congrArg some he),
   fun he=>Option.some.inj ((coeGetCF a h).trans he)⟩

theorem eqGetIff {a:α} {b:Option α} (h:b≠none) :
    a=getCF b h ↔ some a=b :=
  ⟨fun he=>(congrArg some he).trans (coeGetCF b h),
   fun he=>Option.some.inj (he.trans (coeGetCF b h).symm)⟩

theorem getInj {a b:Option α} (ha:a≠none) (hb:b≠none) :
    getCF a ha=getCF b hb ↔ a=b :=
  ⟨fun he=>(coeGetCF a ha).symm.trans ((congrArg some he).trans (coeGetCF b hb)),
   fun he=>by cases he;rfl⟩

theorem mapNoneIff {f:α→β} {a:Option α} :
    a.map f=none ↔ a=none := by
  obtain h|⟨b,h⟩ := caseTag cert a
  · subst a; exact ⟨fun _=>rfl,fun _=>rfl⟩
  · subst a
    exact ⟨fun e=>False.elim (by exact nomatch e),fun e=>False.elim (by exact nomatch e)⟩

theorem mapEqSome' {f:α→β} {y:β} {v:Option α} :
    v.map f=some y ↔ ∃ x,v=some x ∧ f x=y := mapMem cert f v y

theorem someEqMap' {f:α→β} {y:β} {v:Option α} :
    some y=v.map f ↔ ∃ x,v=some x ∧ f x=y :=
  ⟨fun h=>mapEqSome'.mp h.symm,fun h=>(mapEqSome'.mpr h).symm⟩

theorem mapMapCF (h:β→γ) (g:α→β) (a:Option α) :
    (a.map g).map h=a.map (h∘g) := by
  obtain e|⟨b,e⟩ := caseTag cert a <;> subst a <;> rfl

theorem compMapCF (h:β→γ) (g:α→β) (a:Option α) :
    a.map (h∘g)=(a.map g).map h := (mapMapCF h g a).symm

theorem mapInj {f:α→β} (hf:Function.Injective f) :
    Function.Injective (fun a:Option α=>a.map f) := by
  intro a b h
  obtain he|⟨x,he⟩ := caseTag cert a
  · subst a; exact (mapNoneIff.mp h.symm).symm
  · subst a
    obtain ⟨y,hy,eq⟩ := mapEqSome'.mp h.symm
    exact (congrArg some (hf eq)).symm.trans hy.symm

def map2CF (f:α→β→γ) (a:Option α) (b:Option β) := a.bind (fun x=>b.map (f x))

theorem map2NoneRight (f:α→β→γ) (a:Option α) :
    map2CF f a none=none := by
  obtain h|⟨b,h⟩ := caseTag cert a <;> subst a <;> rfl

theorem map2SomeRight (f:α→β→γ) (a:Option α) (b:β) :
    map2CF f a (some b)=a.map (fun a=>f a b) := by
  obtain h|⟨c,h⟩ := caseTag cert a <;> subst a <;> rfl

theorem map2NoneIff {f:α→β→γ} {a:Option α} {b:Option β} :
    map2CF f a b=none ↔ a=none ∨ b=none := by
  obtain h|⟨x,h⟩ := caseTag cert a
  · subst a; exact ⟨fun _=>Or.inl rfl,fun _=>rfl⟩
  subst a
  obtain h|⟨y,h⟩ := caseTag cert b
  · subst b; exact ⟨fun _=>Or.inr rfl,fun _=>rfl⟩
  subst b
  exact ⟨fun e=>False.elim (by exact nomatch e),
    fun e=>False.elim (e.elim (fun h=>by exact nomatch h) (fun h=>by exact nomatch h))⟩
end Peanlib.CloudExtendedObservers
