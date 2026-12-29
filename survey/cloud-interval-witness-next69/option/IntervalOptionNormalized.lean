import OptionBasicExact
import Replay
import Mathlib.Algebra.Order.Interval.Basic
namespace Peanlib.CloudIntervalOptionNormalized
open Peanlib.OptionBasicExact
universe u v w
variable {α:Type u} {β:Type v} {γ:Type w}
abbrev cert : Cert := Replay.exportedNegative
set_option maxHeartbeats 0

theorem canLiftExact [LE α] :
    CanLift (Option (NonemptyInterval α)) (NonemptyInterval α) some (fun r=>r≠none) := by
  constructor
  intro r h
  obtain e|⟨a,e⟩:=caseTag cert r
  · exact False.elim (h e)
  · exact ⟨a,e.symm⟩

theorem forallExact [LE α] {p:Option (NonemptyInterval α)→Prop} :
    (∀ s,p s) ↔ p none ∧ ∀ s:NonemptyInterval α,p (some s) := by
  constructor
  · intro h;exact ⟨h _,fun a=>h _⟩
  · intro h x
    obtain e|⟨a,e⟩:=caseTag cert x
    · exact e.symm ▸ h.1
    · exact e.symm ▸ h.2 a

theorem existsExact [LE α] {p:Option (NonemptyInterval α)→Prop} :
    (∃ s,p s) ↔ p none ∨ ∃ s:NonemptyInterval α,p (some s) := by
  constructor
  · intro ⟨x,h⟩
    obtain e|⟨a,e⟩:=caseTag cert x
    · exact Or.inl (e ▸ h)
    · exact Or.inr ⟨a,e ▸ h⟩
  · intro h
    cases h with
    | inl h=>exact ⟨none,h⟩
    | inr h=>obtain ⟨a,h⟩:=h;exact ⟨some a,h⟩

theorem mapMapExact [Preorder α] [Preorder β] [Preorder γ] (g:β→o γ) (f:α→o β)
    (s:Option (NonemptyInterval α)) :
    (s.map (NonemptyInterval.map f)).map (NonemptyInterval.map g)=s.map (NonemptyInterval.map (g.comp f)) := by
  obtain h|⟨a,h⟩:=caseTag cert s <;> subst s <;> rfl

def dualPayload [LE α] (s:NonemptyInterval α) : NonemptyInterval αᵒᵈ :=
  ⟨(s.snd,s.fst),s.fst_le_snd⟩
def dualMapCF [Preorder α] [Preorder β] (f:α→o β) (s:NonemptyInterval αᵒᵈ) : NonemptyInterval βᵒᵈ :=
  ⟨(f s.fst,f s.snd), f.monotone s.fst_le_snd⟩

theorem dualMapExact [Preorder α] [Preorder β] (f:α→o β) (s:Option (NonemptyInterval α)) :
    (s.map (NonemptyInterval.map f)).map dualPayload=(s.map dualPayload).map (dualMapCF f) := by
  obtain h|⟨a,h⟩:=caseTag cert s <;> subst s <;> rfl

def setCF [Preorder α] (s:Option (NonemptyInterval α)) : Set α :=
  match s with | none=>∅ | some s=>Set.Icc s.fst s.snd

def memCF [Preorder α] (a:α) (s:Option (NonemptyInterval α)) : Prop := setCF s a

theorem subsetMapExact [PartialOrder α] [PartialOrder β] (f:α→o β) (s:Option (NonemptyInterval α)) :
    ∀ b:β,(∃ a:α,memCF a s ∧ f a=b)→memCF b (s.map (NonemptyInterval.map f)) := by
  intro b ⟨a,ha,he⟩
  obtain h|⟨x,h⟩:=caseTag cert s
  · subst s;exact False.elim ha
  · subst s;subst b;exact ⟨f.monotone ha.1,f.monotone ha.2⟩

theorem subsetIffExact [PartialOrder α] {s t:Option (NonemptyInterval α)} :
    (∀ a:α,memCF a s→memCF a t) ↔ WithBot.LE s t := by
  obtain hs|⟨x,hs⟩:=caseTag cert s
  · subst s;exact ⟨fun _=>WithBot.LE.bot_le _,fun _ _ h=>False.elim h⟩
  subst s
  obtain ht|⟨y,ht⟩:=caseTag cert t
  · subst t
    exact ⟨fun h=>False.elim (h x.fst ⟨le_rfl,x.fst_le_snd⟩),fun h=>by cases h⟩
  subst t
  constructor
  · intro h
    exact WithBot.LE.coe_le_coe ⟨(h x.fst ⟨le_rfl,x.fst_le_snd⟩).1,(h x.snd ⟨x.fst_le_snd,le_rfl⟩).2⟩
  · intro h a ha
    cases h with
    | coe_le_coe h => exact ⟨le_trans h.1 ha.1,le_trans ha.2 h.2⟩
end Peanlib.CloudIntervalOptionNormalized
