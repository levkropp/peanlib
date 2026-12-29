import IntervalPairDraft
namespace Peanlib.CloudIntervalPairDual
open Peanlib.ScopeProdPair
universe u v w
variable {α:Type u} {β:Type v} {γ:Type w}
abbrev cert : Peanlib.SumBasicExact.Cert := Replay.exportedNegative
set_option maxHeartbeats 0
private theorem eqPair [LE α] (s t:NonemptyInterval α) (hf:s.fst=t.fst) (hs:s.snd=t.snd) : s=t :=
  Peanlib.CloudIntervalPair.toProdInjExact (pairFromComponentsPA cert _ _ hf hs)

def dualCF [LE α] (s:NonemptyInterval α) : NonemptyInterval αᵒᵈ :=
  ⟨(s.snd,s.fst),s.fst_le_snd⟩

def pureDualCF [Preorder α] (a:α) : NonemptyInterval αᵒᵈ :=
  ⟨(a,a),le_rfl⟩

theorem dualPureExact [Preorder α] (a:α) :
    dualCF (NonemptyInterval.pure a)=pureDualCF a :=
  eqPair _ _ rfl rfl

def dualMapCF [Preorder α] [Preorder β] (f:α→o β) (s:NonemptyInterval αᵒᵈ) : NonemptyInterval βᵒᵈ :=
  ⟨(f s.fst,f s.snd),f.monotone s.fst_le_snd⟩

theorem dualMapExact [Preorder α] [Preorder β] (f:α→o β) (s:NonemptyInterval α) :
    dualCF (s.map f)=dualMapCF f (dualCF s) :=
  eqPair _ _ rfl rfl

def dualMap2CF [Preorder α] [Preorder β] [Preorder γ]
    (f:α→β→γ) (h₀:∀ b,Monotone fun a=>f a b) (h₁:∀ a,Monotone (f a))
    (s:NonemptyInterval αᵒᵈ) (t:NonemptyInterval βᵒᵈ) : NonemptyInterval γᵒᵈ :=
  ⟨(f s.fst t.fst, f s.snd t.snd),le_trans (h₀ _ s.fst_le_snd) (h₁ _ t.fst_le_snd)⟩

theorem dualMap2Exact [Preorder α] [Preorder β] [Preorder γ]
    (f:α→β→γ) (h₀:∀ b,Monotone fun a=>f a b) (h₁:∀ a,Monotone (f a))
    (s:NonemptyInterval α) (t:NonemptyInterval β) :
    dualCF (NonemptyInterval.map₂ f h₀ h₁ s t)=dualMap2CF f h₀ h₁ (dualCF s) (dualCF t) :=
  eqPair _ _ rfl rfl
end Peanlib.CloudIntervalPairDual
