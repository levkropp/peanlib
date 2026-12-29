-- Source-only candidates. Genuine checked PA option-tag classification
-- for extended natural payloads, finite arithmetic and supplied native maps.
import OptionExtendedMonotoneDraft
import OptionExtendedOrderInstancesDraft
import Mathlib.Data.ENat.Basic
namespace Peanlib.CloudENatFinitePayload
open Peanlib.CloudExtendedScalar Peanlib.OptionBasicExact
open Peanlib.CloudExtendedMonotone Peanlib.CloudExtendedObservers
universe u v
variable {α:Type u}
set_option maxHeartbeats 0

theorem canLiftExact : CanLift ℕ∞ ℕ (↑) (· ≠ ⊤) := by
  constructor
  intro x hx
  obtain h|⟨n,h⟩ := caseTag cert (show Option Nat from x)
  · exact False.elim (hx h)
  · exact ⟨n,h.symm⟩

theorem natInductionExact {motive : ℕ∞ → Prop} (a : ℕ∞) (zero : motive 0)
    (succ : ∀ n : ℕ, motive n → motive n.succ)
    (top : (∀ n : ℕ, motive n) → motive ⊤) : motive a := by
  have f : ∀ n:Nat, motive n := by
    intro n
    induction n with
    | zero => exact zero
    | succ n ih => exact succ n ih
  obtain h|⟨n,h⟩ := caseTag cert (show Option Nat from a)
  · change a=⊤ at h
    exact h.symm ▸ top f
  · change a=(n:ℕ∞) at h
    exact h.symm ▸ f n

theorem forallNeTopExact {p:ℕ∞→Prop} :
    (∀ x:ℕ∞,x≠⊤→p x) ↔ ∀ x:Nat,p x := by
  constructor
  · intro h n
    exact h n (fun bad=>by cases bad)
  · intro h x hx
    obtain e|⟨n,e⟩ := caseTag cert (show Option Nat from x)
    · exact False.elim (hx e)
    · change x=(n:ℕ∞) at e
      exact e.symm ▸ h n

theorem existsNeTopExact {p:ℕ∞→Prop} :
    (∃ x:ℕ∞,x≠⊤ ∧ p x) ↔ ∃ x:Nat,p x := by
  constructor
  · intro ⟨x,hx,h⟩
    obtain e|⟨n,e⟩ := caseTag cert (show Option Nat from x)
    · exact False.elim (hx e)
    · change x=(n:ℕ∞) at e
      exact ⟨n,e ▸ h⟩
  · intro ⟨n,h⟩
    exact ⟨n, (fun bad => by cases bad), h⟩

theorem mapEqTopIffExact {n:ℕ∞} {α:Type u} {f:Nat→α} : ENat.map f n=⊤ ↔ n=⊤ := by
  change (Option.map f n=none ↔ n=none)
  exact mapNoneIff

theorem strictMonoMapIffExact {f:Nat→α} [Preorder α] :
    StrictMono (ENat.map f) ↔ StrictMono f := by
  change (∀ ⦃x y:Option Nat⦄, WithBot.LT (α:=Natᵒᵈ) y x→WithBot.LT (α:=αᵒᵈ) (y.map f) (x.map f)) ↔ StrictMono f
  exact topMapStrictIff

theorem monotoneMapIffExact {f:Nat→α} [Preorder α] :
    Monotone (ENat.map f) ↔ Monotone f := by
  change (∀ ⦃x y:Option Nat⦄, WithBot.LE (α:=Natᵒᵈ) y x→WithBot.LE (α:=αᵒᵈ) (y.map f) (x.map f)) ↔ Monotone f
  exact topMapMonoIff

private theorem payloadCastMonotone [AddMonoidWithOne α] [PartialOrder α] [AddLeftMono α] [ZeroLEOneClass α] :
    Monotone (Nat.cast:Nat→α) := by
  intro m n hm
  induction hm with
  | refl => exact le_rfl
  | step h ih =>
    rw [Nat.cast_succ]
    exact le_trans ih (le_add_of_nonneg_right ZeroLEOneClass.zero_le_one)

private theorem payloadCastNonneg [AddMonoidWithOne α] [PartialOrder α] [AddLeftMono α] [ZeroLEOneClass α] (n:Nat) :
    (0:α)≤n := by
  have h := (payloadCastMonotone (α:=α)) (Nat.zero_le n)
  rw [Nat.cast_zero] at h
  exact h

private theorem payloadCastStrictMono [AddMonoidWithOne α] [PartialOrder α] [AddLeftMono α] [ZeroLEOneClass α] [CharZero α] :
    StrictMono (Nat.cast:Nat→α) := by
  intro m n h
  exact lt_of_le_of_ne ((payloadCastMonotone (α:=α)) (Nat.le_of_lt h))
    (fun he => Nat.ne_of_lt h (CharZero.cast_injective he))

theorem mapNatCastNonnegExact {n:ℕ∞} [AddMonoidWithOne α] [PartialOrder α] [AddLeftMono α] [ZeroLEOneClass α] :
    (0:WithTop α)≤n.map (Nat.cast:Nat→α) := by
  obtain e|⟨k,e⟩ := caseTag cert (show Option Nat from n)
  · change n=⊤ at e;subst n
    exact WithBot.LE.bot_le (α:=αᵒᵈ) (some 0)
  · change n=(k:ℕ∞) at e;subst n
    exact WithBot.LE.coe_le_coe (α:=αᵒᵈ) (payloadCastNonneg k)

theorem mapNatCastStrictMonoExact [AddMonoidWithOne α] [PartialOrder α] [AddLeftMono α]
    [ZeroLEOneClass α] [CharZero α] :
    StrictMono (ENat.map (Nat.cast:Nat→α)) :=
  strictMonoMapIffExact.mpr payloadCastStrictMono

theorem mapNatCastInjectiveExact [AddMonoidWithOne α] [PartialOrder α] [AddLeftMono α]
    [ZeroLEOneClass α] [CharZero α] :
    Function.Injective (ENat.map (Nat.cast:Nat→α)) := by
  intro x y h
  obtain ex|⟨a,ex⟩ := caseTag cert (show Option Nat from x)
  · obtain ey|⟨b,ey⟩ := caseTag cert (show Option Nat from y)
    · exact ex.trans ey.symm
    · change x=⊤ at ex;change y=(b:ℕ∞) at ey;subst x;subst y;cases h
  obtain ey|⟨b,ey⟩ := caseTag cert (show Option Nat from y)
  · change x=(a:ℕ∞) at ex;change y=⊤ at ey;subst x;subst y;cases h
  change x=(a:ℕ∞) at ex;change y=(b:ℕ∞) at ey;subst x;subst y
  change some (a:α)=some (b:α) at h
  exact congrArg some ((payloadCastStrictMono (α:=α)).injective (Option.some.inj h))

theorem mapNatCastInjExact {m n:ℕ∞} [AddMonoidWithOne α] [PartialOrder α] [AddLeftMono α]
    [ZeroLEOneClass α] [CharZero α] :
    ENat.map (Nat.cast:Nat→α) m=ENat.map Nat.cast n ↔ m=n :=
  ⟨fun h => mapNatCastInjectiveExact (α:=α) h,congrArg (ENat.map (Nat.cast:Nat→α))⟩

theorem mapNatCastEqZeroExact {n:ℕ∞} [AddMonoidWithOne α] [PartialOrder α] [AddLeftMono α]
    [ZeroLEOneClass α] [CharZero α] :
    ENat.map (Nat.cast:Nat→α) n=0 ↔ n=0 := by
  have z : ENat.map (Nat.cast:Nat→α) 0 = 0 := by
    change some ((0:Nat):α) = some (0:α)
    exact congrArg some Nat.cast_zero
  rw [← z]
  exact mapNatCastInjExact

theorem mapAddExact {β:Type u} {F:Type v} [Add β] [FunLike F Nat β] [AddHomClass F Nat β]
    (f:F) (a b:ℕ∞) : ENat.map f (a+b)=ENat.map f a + ENat.map f b := by
  change (plusCF a b).map f=plusCF (a.map f) (b.map f)
  exact Peanlib.CloudExtendedOrderInstances.mapAddCF f a b
end Peanlib.CloudENatFinitePayload
