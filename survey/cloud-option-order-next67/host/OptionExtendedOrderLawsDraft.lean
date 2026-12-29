-- Source-only: lift finite tag cases to native supplied order witnesses.
import OptionExtendedLastRepairs
namespace Peanlib.CloudExtendedOrderLaws
open Peanlib.CloudExtendedScalar Peanlib.OptionBasicExact
universe u
variable {α:Type u}
set_option maxHeartbeats 0

theorem botTotal [LE α] [@Std.Total α (· ≤ ·)] :
    @Std.Total (WithBot α) (· ≤ ·) := by
  constructor
  intro x y
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x; exact Or.inl (WithBot.LE.bot_le y)
  subst x
  obtain hy|⟨b,hy⟩ := caseTag cert y
  · subst y; exact Or.inr (WithBot.LE.bot_le _)
  subst y
  exact (Std.Total.total a b).elim (fun h=>Or.inl (WithBot.LE.coe_le_coe h))
    (fun h=>Or.inr (WithBot.LE.coe_le_coe h))

theorem topTotal [LE α] [@Std.Total α (· ≤ ·)] :
    @Std.Total (WithTop α) (· ≤ ·) := by
  constructor
  intro x y
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x;exact Or.inr (show WithBot.LE (α:=αᵒᵈ) none y from WithBot.LE.bot_le _)
  subst x
  obtain hy|⟨b,hy⟩ := caseTag cert y
  · subst y;exact Or.inl (show WithBot.LE (α:=αᵒᵈ) none (some a) from WithBot.LE.bot_le _)
  subst y
  exact (@Std.Total.total α (· ≤ ·) ‹@Std.Total α (· ≤ ·)› a b).elim
    (fun h=>Or.inl (show WithBot.LE (α:=αᵒᵈ) (some b) (some a) from WithBot.LE.coe_le_coe h))
    (fun h=>Or.inr (show WithBot.LE (α:=αᵒᵈ) (some a) (some b) from WithBot.LE.coe_le_coe h))

theorem botNoTop [LE α] [NoTopOrder α] [Nonempty α] : NoTopOrder (WithBot α) := by
  constructor
  intro x
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x
    exact ‹Nonempty α›.elim (fun a=>⟨some a,fun bad=>by cases bad⟩)
  subst x
  obtain ⟨b,hb⟩ := exists_not_le a
  exact ⟨some b,fun h=>by cases h with | coe_le_coe h=>exact hb h⟩

theorem topNoBot [LE α] [NoBotOrder α] [Nonempty α] : NoBotOrder (WithTop α) := by
  constructor
  intro x
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x
    exact ‹Nonempty α›.elim (fun a=>⟨some a,fun bad=>by
      change WithBot.LE (α:=αᵒᵈ) (some a) none at bad
      cases bad⟩)
  subst x
  obtain ⟨b,hb⟩ := exists_not_ge a
  exact ⟨some b,fun h=>by
    change WithBot.LE (α:=αᵒᵈ) (some b) (some a) at h
    cases h with | coe_le_coe h=>exact hb h⟩

theorem botNoMax [LT α] [NoMaxOrder α] [Nonempty α] : NoMaxOrder (WithBot α) := by
  constructor
  intro x
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x;exact ‹Nonempty α›.elim (fun a=>⟨some a,WithBot.LT.bot_lt a⟩)
  subst x
  obtain ⟨b,hb⟩ := exists_gt a
  exact ⟨some b,WithBot.LT.coe_lt_coe hb⟩

theorem topNoMin [LT α] [NoMinOrder α] [Nonempty α] : NoMinOrder (WithTop α) := by
  constructor
  intro x
  obtain hx|⟨a,hx⟩ := caseTag cert x
  · subst x
    exact ‹Nonempty α›.elim (fun a=>⟨some a,show WithBot.LT (α:=αᵒᵈ) none (some a) from WithBot.LT.bot_lt (α:=αᵒᵈ) a⟩)
  subst x
  obtain ⟨b,hb⟩ := exists_lt a
  exact ⟨some b,show WithBot.LT (α:=αᵒᵈ) (some a) (some b) from WithBot.LT.coe_lt_coe hb⟩

theorem botDenseIff [LT α] [NoMinOrder α] :
    DenselyOrdered (WithBot α) ↔ DenselyOrdered α := by
  constructor
  · intro D
    constructor
    intro a b hab
    obtain ⟨x,hx,hy⟩ := @DenselyOrdered.dense (WithBot α) _ D (some a) (some b)
      (WithBot.LT.coe_lt_coe hab)
    obtain h0|⟨c,h0⟩ := caseTag cert x
    · subst x;cases hx
    subst x
    cases hx with | coe_lt_coe hx =>
      cases hy with | coe_lt_coe hy =>exact ⟨c,hx,hy⟩
  · intro D;constructor;intro x y hxy
    obtain hy|⟨b,hy⟩ := caseTag cert y
    · subst y;cases hxy
    subst y
    obtain hx|⟨a,hx⟩ := caseTag cert x
    · subst x
      obtain ⟨c,hc⟩ := exists_lt b
      exact ⟨some c,WithBot.LT.bot_lt c,WithBot.LT.coe_lt_coe hc⟩
    subst x
    cases hxy with |coe_lt_coe hxy =>
      obtain ⟨c,hc,hd⟩ := @DenselyOrdered.dense α _ D a b hxy
      exact ⟨some c,WithBot.LT.coe_lt_coe hc,WithBot.LT.coe_lt_coe hd⟩

theorem topDenseIff [LT α] [NoMaxOrder α] :
    DenselyOrdered (WithTop α) ↔ DenselyOrdered α := by
  constructor
  · intro D;constructor;intro a b hab
    obtain ⟨x,hx,hy⟩ := @DenselyOrdered.dense (WithTop α) _ D (some a) (some b)
      (show WithBot.LT (α:=αᵒᵈ) (some b) (some a) from WithBot.LT.coe_lt_coe hab)
    change WithBot.LT (α:=αᵒᵈ) x (some a) at hx
    change WithBot.LT (α:=αᵒᵈ) (some b) x at hy
    obtain h0|⟨c,h0⟩ := caseTag cert x
    · subst x;cases hy
    subst x
    cases hx with |coe_lt_coe hx =>
      cases hy with |coe_lt_coe hy =>exact ⟨c,hx,hy⟩
  · intro D;constructor;intro x y hxy
    change WithBot.LT (α:=αᵒᵈ) y x at hxy
    obtain hx|⟨a,hx⟩ := caseTag cert x
    · subst x;cases hxy
    subst x
    obtain hy|⟨b,hy⟩ := caseTag cert y
    · subst y
      obtain ⟨c,hc⟩ := exists_gt a
      exact ⟨some c,
        show WithBot.LT (α:=αᵒᵈ) (some c) (some a) from WithBot.LT.coe_lt_coe hc,
        show WithBot.LT (α:=αᵒᵈ) none (some c) from WithBot.LT.bot_lt (α:=αᵒᵈ) c⟩
    subst y
    cases hxy with |coe_lt_coe hxy =>
      obtain ⟨c,hc,hd⟩ := @DenselyOrdered.dense α _ D a b hxy
      exact ⟨some c,
        show WithBot.LT (α:=αᵒᵈ) (some c) (some a) from WithBot.LT.coe_lt_coe hc,
        show WithBot.LT (α:=αᵒᵈ) (some b) (some c) from WithBot.LT.coe_lt_coe hd⟩

theorem botDense [LT α] [DenselyOrdered α] [NoMinOrder α] : DenselyOrdered (WithBot α) :=
  botDenseIff.mpr inferInstance

theorem topDense [LT α] [DenselyOrdered α] [NoMaxOrder α] : DenselyOrdered (WithTop α) :=
  topDenseIff.mpr inferInstance
end Peanlib.CloudExtendedOrderLaws
