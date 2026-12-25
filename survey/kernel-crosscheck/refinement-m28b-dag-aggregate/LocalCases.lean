import DBatch00
import DBatch45
open Lean4Lean CompactDependent ActualDerives
namespace LocalCases
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
theorem exact00 (c:DerivesRaw.Case) (hc:c∈DerivesBatch00.cases) :
  ∃ rows p, decode DerivesBatch00.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch00.complete
  unfold DerivesBatch00.checked at h
  cases hd:decode DerivesBatch00.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact00
end LocalCases