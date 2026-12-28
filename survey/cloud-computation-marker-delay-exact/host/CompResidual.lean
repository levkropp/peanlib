-- Source-only draft. Compile against prior computation-relation GroupedPort
-- and exact seq-length Replay, not the different SeqPrefix Replay.
import GroupedPort
namespace Peanlib.ComputationResidualDraft
open Computation Peanlib.ComputationLength Peanlib.ComputationResults
open Peanlib.ComputationBindResults Peanlib.ComputationRelation
universe u v
private abbrev c := Replay.exportedNegative

-- Existing PA least marker uniqueness supplies a canonical observation for
-- arbitrary terminating inputs. It is not a proof about arbitrary unobserved
-- infinite functions.
theorem leftUnique {α : Type u} : Relator.LeftUnique ((· ∈ ·) : α → Computation α → Prop) :=
  fun _ _ _ ha hb => memUniquePA c _ ha hb

-- Recover a first *actual* successful read from any eventual witness.
theorem fromMembership {α:Type u} {s:Computation α} {a:α} (h:a∈s) :
    ∃ n, resultsCF s a n := by
  let ht:Terminates s:=⟨⟨a,h⟩⟩
  have eq:=getEqPA c s ht h
  have r:=resultGetPA c s ht
  exact ⟨lengthCF s ht,eq ▸ r⟩

theorem resultAtTerm {α:Type u} (s:Computation α) [ht:Terminates s] {a:α} (h:a∈s) :
    resultsCF s a (lengthCF s ht) :=
  getEqPA c s ht h ▸ resultGetPA c s ht

theorem resultLengthUnique {α:Type u} {s:Computation α} {a b:α} {m n:Nat}
    (ha:resultsCF s a m) (hb:resultsCF s b n) : m=n := by
  obtain ⟨am,hm⟩:=ha
  obtain ⟨bm,hn⟩:=hb
  let ht:Terminates s:=⟨⟨a,am⟩⟩
  have hmarkm : marked s m := hm ▸ markerSpecPA c s ht
  have hmarkn : marked s n := hn ▸ markerSpecPA c s ht
  have lmn : m≤n := hm ▸ markerBoundPA c s ht n hmarkn
  have lnm : n≤m := hn ▸ markerBoundPA c s ht m hmarkm
  exact Nat.le_antisymm lmn lnm

-- A successful one-step delay retains value and advances actual first
-- successful marker by one; membership itself is just the observed projection.
theorem forwardDelay {α:Type u} {s:Computation α} {a:α} (h:a∈s) : a∈think s := by
  obtain ⟨n,r⟩:=fromMembership h
  obtain ⟨h',_⟩:=resultThinkPA c r
  exact h'
theorem backwardDelay {α:Type u} {s:Computation α} {a:α} (h:a∈think s) : a∈s := by
  obtain ⟨n,r⟩:=fromMembership h
  obtain ⟨m,⟨hs,_⟩,_⟩:=ofResultThinkPA c r
  exact hs
theorem delayIff {α:Type u} {s:Computation α} {a:α} :
    ∀ n:Nat,a∈thinkN s n↔a∈s := by
  intro n
  constructor
  · intro h
    induction n with
    | zero=>exact h
    | succ n ih=>exact ih (backwardDelay h)
  · intro h
    obtain ⟨m,r⟩:=fromMembership h
    obtain ⟨hm,_⟩:=resultThinkNPA c n r
    exact hm

theorem terminatesDelay {α:Type u} (s:Computation α) [ht:Terminates s] :
    Terminates (think s) := ⟨⟨getCF c s ht,forwardDelay (getMemPA c s ht)⟩⟩
theorem terminatesUndelay {α:Type u} {s:Computation α} (h:Terminates (think s)) :
    Terminates s := ⟨⟨getCF c (think s) h,backwardDelay (getMemPA c (think s) h)⟩⟩
theorem terminatesDelayN {α:Type u} (s:Computation α) [ht:Terminates s] (n:Nat):
    Terminates (thinkN s n) :=
  ⟨⟨getCF c s ht,(delayIff n).mpr (getMemPA c s ht)⟩⟩
theorem terminatesUndelayN {α:Type u} (s:Computation α) (n:Nat) (h:Terminates (thinkN s n)) :
    Terminates s :=
  ⟨⟨getCF c (thinkN s n) h,(delayIff n).mp (getMemPA c (thinkN s n) h)⟩⟩
theorem equivDelay {α:Type u} (s:Computation α) : Computation.Equiv (think s) s :=
  fun _=>⟨backwardDelay,forwardDelay⟩
theorem equivDelayN {α:Type u} (s:Computation α) (n:Nat) : Computation.Equiv (thinkN s n) s :=
  fun _=>delayIff n

theorem terminateBind {α:Type u} {β:Type v} (s:Computation α) (f:α→Computation β)
    [hs:Terminates s] [hf:Terminates (f (getCF c s hs))] :
    Terminates (Peanlib.ComputationBindCore.bindCF s f) := bindTermPA c s f hs hf

-- Full native relation only, using actual finite witness uniqueness
-- when the bounded successful marker occurs. No coinductive arbitrary C.
theorem liftRelProcess {α:Type u} {β:Type v} {R:α→β→Prop} {s:Computation α} {t:Computation β} :
    LiftRel R s t ↔ (Terminates s↔Terminates t) ∧ ∀ {a b},a∈s→b∈t→R a b := by
  constructor
  · intro h
    constructor
    · exact ⟨fun ⟨⟨a,ha⟩⟩=>let ⟨b,hb,_⟩:=h.1 ha;⟨⟨b,hb⟩⟩,
        fun ⟨⟨b,hb⟩⟩=>let ⟨a,ha,_⟩:=h.2 hb;⟨⟨a,ha⟩⟩⟩
    · intro a b ha hb;exact relOfLiftPA c h ha hb
  · intro h
    exact ⟨fun ha=>let ⟨⟨b,hb⟩⟩:=h.1.mp ⟨⟨_,ha⟩⟩;⟨b,hb,h.2 ha hb⟩,
      fun hb=>let ⟨⟨a,ha⟩⟩:=h.1.mpr ⟨⟨_,hb⟩⟩;⟨a,ha,h.2 ha hb⟩⟩

theorem liftDelayLeft {α:Type u} {β:Type v} (R:α→β→Prop) (s:Computation α) (t:Computation β) :
    LiftRel R (think s) t ↔ LiftRel R s t :=
  ⟨fun h=>⟨fun ha=>h.1 (forwardDelay ha),fun hb=>let ⟨a,ha,r⟩:=h.2 hb;⟨a,backwardDelay ha,r⟩⟩,
   fun h=>⟨fun ha=>h.1 (backwardDelay ha),fun hb=>let ⟨a,ha,r⟩:=h.2 hb;⟨a,forwardDelay ha,r⟩⟩⟩
theorem liftDelayRight {α:Type u} {β:Type v} (R:α→β→Prop) (s:Computation α) (t:Computation β) :
    LiftRel R s (think t) ↔ LiftRel R s t :=
  ⟨fun h=>⟨fun ha=>let ⟨b,hb,r⟩:=h.1 ha;⟨b,backwardDelay hb,r⟩,fun hb=>h.2 (forwardDelay hb)⟩,
   fun h=>⟨fun ha=>let ⟨b,hb,r⟩:=h.1 ha;⟨b,forwardDelay hb,r⟩,fun hb=>h.2 (backwardDelay hb)⟩⟩
end Peanlib.ComputationResidualDraft
