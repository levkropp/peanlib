import ActualDerives
open Lean4Lean CompactDependent ActualDerives
namespace AllDerivesBatches
abbrev Batch := List DerivesRaw.ValueRow × List DerivesRaw.Case
def checked (b:Batch) : Bool := match decode b.1 #[] with
  | none => false
  | some rows => b.2.all fun c => (checkCase rows c).isSome
theorem checked_exact (b:Batch) (h:checked b=true) (c:DerivesRaw.Case) (hc:c∈b.2) :
    ∃ rows p, decode b.1 #[]=some rows ∧ checkCase rows c=some p ∧
      p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
      rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
      DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  unfold checked at h
  cases hd : decode b.1 #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none => simp [hp] at h2
    | some p => exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩

#print axioms checked_exact
end AllDerivesBatches
