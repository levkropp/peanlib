import AllBatches
import ActualForm
open Lean4Lean CompactDependent
namespace CrossCheck
def sameCase (rows : Array (Nat×RExpr)) (raw : FormRaw.Case)
    (e : Nat × Nat × Nat × RExpr × RExpr) : Bool :=
  match rows[raw.expr]?,rows[raw.ty]? with
  | some l,some r =>
    decide (e.1=raw.event ∧ e.2.1=raw.arg ∧ e.2.2.1=raw.expected ∧
      l.1=raw.arg ∧ r.1=raw.expected ∧ l.2=e.2.2.2.1 ∧ r.2=e.2.2.2.2)
  | _,_=>false

theorem sameCase_exact (rows : Array (Nat×RExpr)) (raw : FormRaw.Case)
    (e : Nat × Nat × Nat × RExpr × RExpr) (h : sameCase rows raw e=true) :
    e.1=raw.event ∧ e.2.1=raw.arg ∧ e.2.2.1=raw.expected ∧
    rows[raw.expr]?=some (raw.arg,e.2.2.2.1) ∧ rows[raw.ty]?=some (raw.expected,e.2.2.2.2) := by
  unfold sameCase at h
  cases hl : rows[raw.expr]? with
  | none=>simp [hl] at h
  | some l=>
    cases hr : rows[raw.ty]? with
    | none=>simp [hl,hr] at h
    | some r=>
      simp [hl,hr] at h
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=h
      exact ⟨h1,h2,h3,by rw [←h4,←h6],by rw [←h5,←h7]⟩

def crossCount : Option (Nat×Nat×Nat) := do
  let rows ← ActualForm.decode FormRaw.nodes #[]
  let ps := FormRaw.cases.zip AllFormBatches.cases
  let ok := ps.filter fun (r,e) => sameCase rows r e
  return (FormRaw.cases.length,AllFormBatches.cases.length,ok.length)
#eval crossCount
#print axioms sameCase_exact
end CrossCheck