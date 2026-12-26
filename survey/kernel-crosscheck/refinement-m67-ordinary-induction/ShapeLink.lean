import WSemantics
import RulePreserve
namespace RustRec
open Lean4Lean RustInd
set_option maxHeartbeats 8000000
universe v

/-- The independent semantic realization of every restricted simple source
signature uses exact constructor ordinal and exact source field count. -/
def shapeArity (s : SimpleSig) (j : Fin s.ctors.length) : Nat :=
  (s.ctors[j.val]'j.isLt).arity
abbrev Shape (s : SimpleSig) := WShape (Fin s.ctors.length) (shapeArity s)

theorem generated_rule_at (s : SimpleSig) (j : Fin s.ctors.length) :
    (genRec s).rules[j.val]?=some (genRule s j.val (s.ctors[j.val]'j.isLt)) := by
  simp [genRec,List.getElem?_map,List.getElem?_zipIdx,j.isLt]

theorem generated_rule_fields (s : SimpleSig) (j : Fin s.ctors.length) :
    ((genRec s).rules[j.val]?).map Rule.nfields=some (shapeArity s j) := by
  rw [generated_rule_at]
  rfl

theorem generated_rule_constructor (s : SimpleSig) (j : Fin s.ctors.length) :
    ((genRec s).rules[j.val]?).map Rule.ctor=some (s.ctors[j.val]'j.isLt).name := by
  rw [generated_rule_at]
  rfl

noncomputable def sourceRecModel (s : SimpleSig) (P : Shape s→Sort v)
    (minors : ∀ (j : Fin s.ctors.length) (fields : Fin (shapeArity s j)→Shape s),
      (∀ i,P (fields i))→P (.node j fields)) (t : Shape s) : P t :=
  eliminate P minors t

/-- Every source generated rule ordinal has exactly the field count used by
this semantic realization and a genuine dependent eliminator equation.
A full interpretation of arbitrary VExpr terms/universes and Rust
declaration generation/execution still must be proved separately. -/
theorem source_rule_semantic (s : SimpleSig) (P : Shape s→Sort v)
    (minors : ∀ (j : Fin s.ctors.length) (fields : Fin (shapeArity s j)→Shape s),
      (∀ i,P (fields i))→P (.node j fields))
    (j : Fin s.ctors.length) (fields : Fin (shapeArity s j)→Shape s) :
    sourceRecModel s P minors (.node j fields)=
      minors j fields (fun i=>sourceRecModel s P minors (fields i)) :=
  eliminate_rule _ _ _ _

#print axioms generated_rule_at
#print axioms generated_rule_fields
#print axioms generated_rule_constructor
#print axioms source_rule_semantic
end RustRec
