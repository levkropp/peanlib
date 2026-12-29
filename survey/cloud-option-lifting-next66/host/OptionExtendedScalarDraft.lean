-- Source-only candidate family. Use the authentic PA binary tag root from
-- OptionBasicExact (already public and stock-checked), not arbitrary
-- carrier classification. WithTop and WithBot are native Option carriers.
import OptionBasicExact
import Replay
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
namespace Peanlib.CloudExtendedScalar
open Peanlib.OptionBasicExact
universe u v
variable {α : Type u} {β : Type v}
set_option maxHeartbeats 0
abbrev cert : Cert := Replay.exportedNegative

def plusCF [Add α] (x y : Option α) : Option α :=
  x.bind fun a => y.map (a+·)

theorem plusNone [Add α] {x y : Option α} :
    plusCF x y=none ↔ x=none ∨ y=none := by
  obtain h|⟨a,h⟩ := caseTag cert x
  · subst x; exact ⟨fun _=>Or.inl rfl,fun _=>rfl⟩
  · subst x
    obtain h|⟨b,h⟩ := caseTag cert y
    · subst y; exact ⟨fun _=>Or.inr rfl,fun _=>rfl⟩
    · subst y
      constructor
      · intro e; exact False.elim (by exact nomatch e)
      · intro h; exact False.elim (h.elim (fun e=>by exact nomatch e) (fun e=>by exact nomatch e))

theorem plusNotNone [Add α] {x y : Option α} :
    plusCF x y≠none ↔ x≠none ∧ y≠none :=
  ⟨fun h=>⟨fun e=>h (plusNone.mpr (Or.inl e)),fun e=>h (plusNone.mpr (Or.inr e))⟩,
   fun h e=>(plusNone.mp e).elim h.1 h.2⟩

theorem plusSome [Add α] : ∀ {a b : Option α} {c : α},
    plusCF a b=some c ↔ ∃ a' b' : α, some a'=a ∧ some b'=b ∧ a'+b'=c := by
  intro a b c
  obtain h|⟨x,h⟩ := caseTag cert a
  · subst a
    constructor
    · intro e; exact False.elim (by exact nomatch e)
    · intro ⟨x,y,hx,_,_⟩; exact False.elim (by exact nomatch hx)
  · subst a
    obtain h|⟨y,h⟩ := caseTag cert b
    · subst b
      constructor
      · intro e; exact False.elim (by exact nomatch e)
      · intro ⟨a',b',_,hy,_⟩; exact False.elim (by exact nomatch hy)
    · subst b
      constructor
      · intro e; exact ⟨x,y,rfl,rfl,Option.some.inj e⟩
      · intro ⟨a',b',hx,hy,h⟩
        cases Option.some.inj hx
        cases Option.some.inj hy
        exact congrArg some h

theorem plusSomeRightNone [Add α] {x : Option α} {b : α} :
    plusCF x (some b)=none ↔ x=none :=
  ⟨fun h=>(plusNone.mp h).elim id (fun e=>False.elim (by exact nomatch e)),
   fun h=>plusNone.mpr (Or.inl h)⟩

theorem plusSomeLeftNone [Add α] {y : Option α} {a : α} :
    plusCF (some a) y=none ↔ y=none :=
  ⟨fun h=>(plusNone.mp h).elim (fun e=>False.elim (by exact nomatch e)) id,
   fun h=>plusNone.mpr (Or.inr h)⟩

theorem plusLeftRegular [Add α] {a : α} (ha : IsAddLeftRegular a) :
    ∀ ⦃x y : Option α⦄, plusCF (some a) x=plusCF (some a) y → x=y := by
  intro x y e
  obtain h|⟨b,h⟩ := caseTag cert x
  · subst x
    exact (plusSomeLeftNone.mp e.symm).symm
  · subst x
    obtain h|⟨c,h⟩ := caseTag cert y
    · subst y; exact False.elim (by exact nomatch e)
    · subst y
      exact congrArg some (ha (Option.some.inj e))

theorem plusRightRegular [Add α] {a : α} (ha : IsAddRightRegular a) :
    ∀ ⦃x y : Option α⦄, plusCF x (some a)=plusCF y (some a) → x=y := by
  intro x y e
  obtain h|⟨b,h⟩ := caseTag cert x
  · subst x
    exact (plusSomeRightNone.mp e.symm).symm
  · subst x
    obtain h|⟨c,h⟩ := caseTag cert y
    · subst y; exact False.elim (by exact nomatch e)
    · subst y
      exact congrArg some (ha (Option.some.inj e))

theorem plusRightInj [Add α] {x y z : Option α} [IsRightCancelAdd α] (hz : z≠none) :
    plusCF x z=plusCF y z ↔ x=y := by
  obtain h|⟨a,h⟩ := caseTag cert z
  · exact False.elim (hz h)
  · subst z
    exact ⟨fun he=>plusRightRegular (IsRightCancelAdd.add_right_cancel a) he,fun h=>congrArg (fun t=>plusCF t (some a)) h⟩

theorem plusRightCancel [Add α] {x y z : Option α} [IsRightCancelAdd α] (hz : z≠none)
    (h : plusCF x z=plusCF y z) : x=y :=
  (plusRightInj hz).mp h

theorem plusLeftInj [Add α] {x y z : Option α} [IsLeftCancelAdd α] (hx : x≠none) :
    plusCF x y=plusCF x z ↔ y=z := by
  obtain h|⟨a,h⟩ := caseTag cert x
  · exact False.elim (hx h)
  · subst x
    exact ⟨fun he=>plusLeftRegular (IsLeftCancelAdd.add_left_cancel a) he,fun h=>congrArg (plusCF (some a)) h⟩

theorem plusLeftCancel [Add α] {x y z : Option α} [IsLeftCancelAdd α] (hx : x≠none)
    (h : plusCF x y=plusCF x z) : y=z :=
  (plusLeftInj hx).mp h

theorem mapEqSome {f : α→β} {o : Option α} {b : β} :
    o.map f=some b ↔ ∃ a, o=some a ∧ f a=b :=
  mapMem cert f o b

theorem someEqMap {f : α→β} {o : Option α} {b : β} :
    some b=o.map f ↔ ∃ a, o=some a ∧ f a=b :=
  ⟨fun h=>mapEqSome.mp h.symm,fun h=>(mapEqSome.mpr h).symm⟩

theorem mapEqZero {f : α→β} {v : Option α} [Zero β] :
    v.map f=some 0 ↔ ∃ a, v=some a ∧ f a=0 := mapEqSome

theorem zeroEqMap {f : α→β} {v : Option α} [Zero β] :
    some 0=v.map f ↔ ∃ a, v=some a ∧ f a=0 := someEqMap

theorem mapEqOne {f : α→β} {v : Option α} [One β] :
    v.map f=some 1 ↔ ∃ a, v=some a ∧ f a=1 := mapEqSome

theorem oneEqMap {f : α→β} {v : Option α} [One β] :
    some 1=v.map f ↔ ∃ a, v=some a ∧ f a=1 := someEqMap

section Cast
variable [AddMonoidWithOne α]
theorem mapEqNatCast {f : β→α} {n : Nat} {a : Option β} :
    a.map f=some (n:α) ↔ ∃ x, a=some x ∧ f x=n := mapEqSome

theorem natCastEqMap {f : β→α} {n : Nat} {a : Option β} :
    some (n:α)=a.map f ↔ ∃ x, a=some x ∧ f x=n := someEqMap

theorem mapEqNumeral {f : β→α} {n : Nat} [n.AtLeastTwo] {a : Option β} :
    a.map f=some (ofNat(n):α) ↔ ∃ x, a=some x ∧ f x=n := mapEqSome

theorem numeralEqMap {f : β→α} {n : Nat} [n.AtLeastTwo] {a : Option β} :
    some (ofNat(n):α)=a.map f ↔ ∃ x, a=some x ∧ f x=n := someEqMap
end Cast
end Peanlib.CloudExtendedScalar
