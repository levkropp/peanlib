import Lean
namespace DirectCodec
inductive Level where
  | zero
  | succ (x : Level)
deriving DecidableEq, Repr
inductive Tree where
  | nat (n : Nat)
  | constant (name : Lean.Name) (levels : List Level)
  | app (f a : Tree)
deriving DecidableEq, Repr
-- Semantic view of the actual Open frame. A frame awaits the first child or
-- has a translated first child, awaiting its second. The nearest parent is
-- first in the stack. Source/target identifiers are interpreted by Tree.
inductive Frame where
  | left (argument : Tree)
  | right (translatedFunction : Tree)
deriving DecidableEq
def Frame.fill : Frame → Tree → Tree
  | .left a, f => .app f a
  | .right f, a => .app f a
def plug (stack : List Frame) (focus : Tree) : Tree :=
  stack.foldl (fun e k => k.fill e) focus
inductive State where
  | descend (current : Tree) (stack : List Frame)
  | returnUp (translated : Tree) (stack : List Frame)
def whole : State → Tree
  | .descend t s | .returnUp t s => plug s t
-- A cache hit is admitted only under the real Carry.known contract.
-- The leaf and parent constructions model actual g.mk semantic identity.
inductive Step : State → State → Prop where
  | known (s) (x y) (identity : y = x) :
      Step (.descend x s) (.returnUp y s)
  | nat (s) (n) : Step (.descend (.nat n) s) (.returnUp (.nat n) s)
  | constant (s) (n ls n' ls') (nameIdentity : n' = n) (levelIdentity : ls' = ls) :
      Step (.descend (.constant n ls) s) (.returnUp (.constant n' ls') s)
  | down (s) (f a) :
      Step (.descend (.app f a) s) (.descend f (.left a :: s))
  | right (s) (f a) :
      Step (.returnUp f (.left a :: s)) (.descend a (.right f :: s))
  | mkApp (s) (f a) :
      Step (.returnUp a (.right f :: s)) (.returnUp (.app f a) s)
theorem step_preserves {u v : State} (h : Step u v) : whole u = whole v := by
  cases h with
  | known _ _ _ h => subst_vars; rfl
  | constant _ _ _ _ _ h₁ h₂ => subst_vars; rfl
  | _ => rfl
inductive Steps : State → State → Prop where
  | done (u) : Steps u u
  | next {u v w} : Step u v → Steps v w → Steps u w
theorem steps_preserve {u v : State} (h : Steps u v) : whole u = whole v := by
  induction h with
  | done => rfl
  | next h _ ih => exact (step_preserves h).trans ih
theorem successful_codec_identity {root result : Tree}
    (run : Steps (.descend root []) (.returnUp result [])) :
    result = root := (steps_preserve run).symm
-- Actual caching/found may insert or replace only entries with identical
-- interpreted trees; extensional law for every subsequent known lookup.
def Good (cache : Lean.Name → Option Tree) (source : Lean.Name → Tree) : Prop :=
  ∀ key result, cache key = some result → result = source key
def insert (cache : Lean.Name → Option Tree) (key : Lean.Name) (value : Tree) :
    Lean.Name → Option Tree := fun k => if k = key then some value else cache k
theorem found_preserves {cache source} (good : Good cache source) {key value}
    (identity : value = source key) : Good (insert cache key value) source := by
  intro k r hit
  by_cases h : k = key
  · subst k; simp [insert] at hit; exact hit.symm.trans identity
  · exact good k r (by simpa [insert,h] using hit)
end DirectCodec
#print axioms DirectCodec.step_preserves
#print axioms DirectCodec.successful_codec_identity
#print axioms DirectCodec.found_preserves

namespace DirectCodec
-- Conservative executable reference: equality checks optional cache output;
-- at most one source operation per transition. No result on bad memo or fuel.
def advance (memo : Tree → Option Tree) : State → Option State
  | .descend t s =>
    match memo t with
    | some r => if r = t then some (.returnUp r s) else none
    | none => match t with
      | .nat n => some (.returnUp (.nat n) s)
      | .constant n ls => some (.returnUp (.constant n ls) s)
      | .app f a => some (.descend f (.left a :: s))
  | .returnUp f (.left a :: s) => some (.descend a (.right f :: s))
  | .returnUp a (.right f :: s) => some (.returnUp (.app f a) s)
  | .returnUp _ [] => none
theorem advance_refines {memo u v} (h : advance memo u = some v) : Step u v := by
  cases u with
  | descend t s =>
    cases hm : memo t with
    | none =>
      cases t <;> simp [advance,hm] at h <;> subst v
      · exact Step.nat _ _
      · exact Step.constant _ _ _ _ _ rfl rfl
      · exact Step.down _ _ _
    | some r =>
      by_cases hr : r = t
      · simp [advance,hm,hr] at h
        subst v
        exact Step.known _ _ _ rfl
      · simp [advance,hm,hr] at h
  | returnUp t s =>
    cases s with
    | nil => simp [advance] at h
    | cons k s =>
      cases k <;> simp [advance] at h <;> subst v
      · exact Step.right _ _ _
      · exact Step.mkApp _ _ _
def run (memo : Tree → Option Tree) : Nat → State → Option Tree
  | _, .returnUp t [] => some t
  | 0, _ => none
  | n+1, u => do
    let v ← advance memo u
    run memo n v
theorem run_refines {memo fuel u r} (h : run memo fuel u = some r) :
    Steps u (.returnUp r []) := by
  induction fuel generalizing u with
  | zero =>
    cases u with
    | descend => simp [run] at h
    | returnUp t s =>
      cases s with
      | nil => simp [run] at h; subst r; exact Steps.done _
      | cons => simp [run] at h
  | succ n ih =>
    cases u with
    | descend t s =>
      cases ha : advance memo (.descend t s) with
      | none => simp [run,ha] at h
      | some v =>
        simp [run,ha] at h
        exact Steps.next (advance_refines ha) (ih h)
    | returnUp t s =>
      cases s with
      | nil => simp [run] at h; subst r; exact Steps.done _
      | cons k s =>
        cases ha : advance memo (.returnUp t (k::s)) with
        | none => simp [run,ha] at h
        | some v =>
          simp [run,ha] at h
          exact Steps.next (advance_refines ha) (ih h)
theorem executable_sound {memo fuel root r}
    (h : run memo fuel (.descend root []) = some r) : r = root :=
  successful_codec_identity (run_refines h)
end DirectCodec
#print axioms DirectCodec.advance_refines
#print axioms DirectCodec.run_refines
#print axioms DirectCodec.executable_sound


