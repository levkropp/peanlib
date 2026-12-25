import Lean4Lean.Theory.Typing.Lemmas
import ProjectionSource
open Lean4Lean
namespace SleanBinder

variable {env : VEnv} {U : Nat} {G : List VExpr}
/-- Rust opens a local of the RIGHT binder's domain ds, whereas the
declarative lambda/Pi rule uses the LEFT domain. Context conversion is
proved in Lean4Lean Typing.Lemmas, not the admitted uniqueness module. -/
theorem lamRight (henv : env.Ordered)
    (domains : env.IsDefEq U G A D (.sort u))
    (bodies : env.IsDefEq U (D::G) b c B) :
    env.IsDefEq U G (.lam A b) (.lam D c) (.forallE A B) :=
  .lamDF domains (domains.symm.defeqDF_l henv bodies)

theorem piRight (henv : env.Ordered)
    (domains : env.IsDefEq U G A D (.sort u))
    (bodies : env.IsDefEq U (D::G) b c (.sort v)) :
    env.IsDefEq U G (.forallE A b) (.forallE D c) (.sort (.imax u v)) :=
  .forallEDF domains (domains.symm.defeqDF_l henv bodies)

/-- Finite chain certificate of actual iterative under_dom/under_next:
each next comparison is in the context extended by the right-hand
domain. The terminal defeq remains an explicit recursive premise. -/
inductive Walk (env : VEnv) (U : Nat) :
    List VExpr → VExpr → VExpr → VExpr → Prop where
  | done {G : List VExpr} : env.IsDefEq U G b c B → Walk env U G b c B
  | lam {G : List VExpr} : env.IsDefEq U G A D (.sort u) → Walk env U (D::G) b c B →
      Walk env U G (.lam A b) (.lam D c) (.forallE A B)
  | pi {G : List VExpr} : env.IsDefEq U G A D (.sort u) → Walk env U (D::G) b c (.sort v) →
      Walk env U G (.forallE A b) (.forallE D c) (.sort (.imax u v))

theorem Walk.sound (henv : env.Ordered) (w : Walk env U G t s T) : env.IsDefEq U G t s T := by
  induction w with
  | done h => exact h
  | lam hd _ ih => exact lamRight henv hd ih
  | pi hd _ ih => exact piRight henv hd ih

/-- If source under_reads is false on both sides, substitution by the
same fresh local or by its unread sentinel produces equal syntactic
readback. This is independent of whether domains are definitionally
equal. The actual Rust read mask implication is an explicit premise. -/
theorem unreadBoth (b c x sentinel : VExpr)
    (hb : ¬ SleanIota.Reads b 0) (hc : ¬ SleanIota.Reads c 0) :
    b.inst sentinel = b.inst x ∧ c.inst sentinel = c.inst x :=
  ⟨SleanProj.inst_unused b sentinel x hb,SleanProj.inst_unused c sentinel x hc⟩

/-- Source def_eq_binding closes locals in reverse order even when the
comparison failed. An abstract stack exercise proves exact restoration. -/
def openAll (stack : List α) (opened : List α) : List α := opened.reverse ++ stack
def closeAll (stack : List α) (opened : List α) : List α :=
  opened.reverse.foldl (fun s _ => s.tail) stack

theorem closeRestores (stack opened : List α) :
    closeAll (openAll stack opened) opened = stack := by
  unfold openAll closeAll
  generalize opened.reverse = rev
  induction rev with
  | nil => rfl
  | cons a rev ih => exact ih

#print axioms lamRight
#print axioms piRight
#print axioms Walk.sound
#print axioms unreadBoth
#print axioms closeRestores
end SleanBinder