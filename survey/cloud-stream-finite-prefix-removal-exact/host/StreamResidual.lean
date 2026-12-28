-- Source-only draft. Prior stream-take-further GroupedPort includes
-- StreamTake finite PA length/read and certified Nat addition.
import GroupedPort
namespace Peanlib.StreamResidualDraft
open Stream' Peanlib.ScopeListSum Peanlib.StreamTake Peanlib.StreamTakeFurther
universe u
private abbrev c:=Replay.exportedNegative

-- Whole native stream equality is proved by reduction after removal
-- of a finite list prefix, not by any arbitrary extensional axiom.
theorem dropAppendBound {α:Type u} {n:Nat} {x:List α} {a:Stream' α} (h:n≤x.length) :
    (appendStream' x a).drop n=appendStream' (x.drop n) a := by
  induction x generalizing n with
  | nil=>have e:n=0:=Nat.eq_zero_of_le_zero h;subst n;rfl
  | cons b l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact ih ((nLeIff _ _).mp
        (Peanlib.SeqPrefix.sLEUnshift (pc c) n l.length ((nLeIff _ _).mpr h)))
theorem dropAppend {α:Type u} (l:List α) (s:Stream' α) :
    (appendStream' l s).drop l.length=s := by
  have h := dropAppendBound (x:=l) (a:=s) (n:=l.length) (Nat.le_refl _)
  have nil : l.drop l.length=[] := by clear h; induction l with | nil=>rfl | cons a l ih=>exact ih
  rw [nil] at h
  exact h

theorem appendTailInjective {α:Type u} (x:List α) (a b:Stream' α)
    (h:appendStream' x a=appendStream' x b) : a=b := by
  have e:=congrArg (Stream'.drop x.length) h
  rw [dropAppend,dropAppend] at e
  exact e
theorem appendTailInj {α:Type u} (x:List α) (a b:Stream' α) :
    appendStream' x a=appendStream' x b↔a=b :=
  ⟨appendTailInjective x a b,fun e=>congrArg (appendStream' x) e⟩
theorem tailInjective {α:Type u} (a:α) : Function.Injective (Stream'.cons a) := by
  intro s t h
  exact appendTailInjective [a] s t h
theorem consInjective {α:Type u} : Function.Injective2 (Stream'.cons (α:=α)) := by
  intro a b s t h
  have e:=congrArg (fun w:Stream' α=>w.get 0) h
  change a=b at e
  subst b
  exact ⟨rfl,tailInjective a h⟩
theorem headInjective {α:Type u} (s:Stream' α) : Function.Injective (fun a=>Stream'.cons a s) :=
  fun _ _ h=>(consInjective h).1

-- Additional full source indexed membership and prefix-composition proofs
-- must genuinely use their PA arithmetic read/index transport. Do not
-- count definitional rfl observer identities just by importing a receipt.
end Peanlib.StreamResidualDraft

#print axioms Peanlib.StreamResidualDraft.dropAppendBound
#print axioms Peanlib.StreamResidualDraft.dropAppend
#print axioms Peanlib.StreamResidualDraft.appendTailInjective
#print axioms Peanlib.StreamResidualDraft.appendTailInj
#print axioms Peanlib.StreamResidualDraft.tailInjective
#print axioms Peanlib.StreamResidualDraft.consInjective
#print axioms Peanlib.StreamResidualDraft.headInjective
