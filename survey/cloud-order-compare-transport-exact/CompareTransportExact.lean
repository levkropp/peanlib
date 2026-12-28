import CompareTagExact
import CompareObservationExact
import Mathlib.Order.Compare
namespace Peanlib.CompareTransportExact
open Ordering OrderDual
open Peanlib.CompareTagExact Peanlib.CompareObservationExact
private abbrev A := Replay.arithmetic
private def tagCode : Ordering → Nat | .lt => 0 | .eq => 1 | .gt => 2
private def leftCode : Ordering → Nat | .lt => 1 | .eq => 0 | .gt => 0
private def rightCode : Ordering → Nat | .lt => 0 | .eq => 0 | .gt => 1
private def reverseCode : Ordering → Ordering | .lt => .gt | .eq => .eq | .gt => .lt
private theorem tagInj {x y : Ordering} (h : tagCode x=tagCode y) : x=y := by cases x <;> cases y <;> first | rfl | contradiction
private theorem balance (o : Ordering) : tagCode o + leftCode o = 1 + rightCode o := by cases o <;> rfl
private theorem complement (o : Ordering) : tagCode o + tagCode o.swap = 2 := by cases o <;> rfl
private theorem expectedReverseBalance (o : Ordering) : tagCode (reverseCode o) + rightCode o = 1 + leftCode o := by cases o <;> rfl
private theorem reverseTag (o : Ordering) : o.swap = reverseCode o := by
  have h := A.2.2.2.2.1 _ _ _ _ (complement o) (balance o)
  exact tagInj (A.2.2.2.1 _ _ _ _ h (expectedReverseBalance o))

theorem comparesSwapCF {α : Type u} [LT α] {a b : α} {o : Ordering} : o.swap.Compares a b ↔ o.Compares b a := by
  rw [reverseTag]
  cases o with
  | lt => exact Iff.rfl
  | eq => exact ⟨Eq.symm,Eq.symm⟩
  | gt => exact Iff.rfl

theorem comparesOfSwapCF {α : Type u} [LT α] {a b : α} {o : Ordering} (h : o.swap.Compares a b) : o.Compares b a :=
  comparesSwapCF.mp h

theorem comparesToSwapCF {α : Type u} [LT α] {a b : α} {o : Ordering} (h : o.Compares b a) : o.swap.Compares a b :=
  comparesSwapCF.mpr h

def dualIn {α : Type u} (a : α) : αᵒᵈ := a
def dualOut {α : Type u} (a : αᵒᵈ) : α := a
private theorem toDualGraph {α : Type u} [LT α] {a b : α} {o : Ordering} :
    Compares o (dualIn a) (dualIn b) ↔ Compares o.swap a b := by
  rw [reverseTag]; cases o <;> exact Iff.rfl
private theorem ofDualGraph {α : Type u} [LT α] {a b : αᵒᵈ} {o : Ordering} :
    Compares o (dualOut a) (dualOut b) ↔ Compares o.swap a b := by
  rw [reverseTag]; cases o <;> exact Iff.rfl

theorem toDualCF {α : Type u} [LT α] {a b : α} {o : Ordering} : Compares o (dualIn a) (dualIn b) ↔ Compares o b a :=
  toDualGraph.trans comparesSwapCF

theorem ofDualCF {α : Type u} [LT α] {a b : αᵒᵈ} {o : Ordering} : Compares o (dualOut a) (dualOut b) ↔ Compares o b a :=
  ofDualGraph.trans comparesSwapCF

theorem cmpSelfCF {α : Type u} [LinearOrder α] (x : α) : cmp x x = .eq :=
  cmpEqCF (show Ordering.Compares .eq x x from rfl)

theorem ltTagCF {α : Type u} [LinearOrder α] {x y : α} (h : x<y) : cmp x y = .lt :=
  cmpEqCF (show Ordering.Compares .lt x y from h)
theorem gtTagCF {α : Type u} [LinearOrder α] {x y : α} (h : x<y) : cmp y x = .gt :=
  cmpEqCF (show Ordering.Compares .gt y x from h)
theorem eqTagCF {α : Type u} [LinearOrder α] {x y : α} (h : x=y) : cmp x y = .eq :=
  cmpEqCF (show Ordering.Compares .eq x y from h)
theorem eqTagRevCF {α : Type u} [LinearOrder α] {x y : α} (h : x=y) : cmp y x = .eq :=
  cmpEqCF (show Ordering.Compares .eq y x from h.symm)

section CompareTwo
variable {α : Type u} [LinearOrder α] {x y : α} {β : Type v} [LinearOrder β] {x' y' : β}
theorem ltIffCF (h : cmp x y = cmp x' y') : x<y ↔ x'<y' := by
  exact (cmpLtIffCF x y).symm.trans ((show cmp x y=.lt ↔ cmp x' y'=.lt from h ▸ Iff.rfl).trans (cmpLtIffCF x' y'))
theorem leIffCF (h : cmp x y = cmp x' y') : x≤y ↔ x'≤y' := by
  have e := ltIffCF ((cmpSymmCF).mp h)
  constructor
  · intro k
    exact le_of_not_gt (fun bad => (not_lt_of_ge k) (e.mpr bad))
  · intro k
    exact le_of_not_gt (fun bad => (not_lt_of_ge k) (e.mp bad))
theorem eqIffCF (h : cmp x y = cmp x' y') : x=y ↔ x'=y' := by
  exact (cmpEqIffCF x y).symm.trans ((show cmp x y=.eq ↔ cmp x' y'=.eq from h ▸ Iff.rfl).trans (cmpEqIffCF x' y'))
end CompareTwo

theorem comparesImplCF {α : Type u} {β : Type v} [LinearOrder α] [Preorder β] {a b : α} {a' b' : β}
    (h : ∀ {o}, Compares o a b → Compares o a' b') (o : Ordering) : Compares o a b ↔ Compares o a' b' := by
  constructor
  · exact h
  · intro ho
    have hx := cmpComparesCF a b
    have e := obsInjCF (h hx) ho
    rw [←e]; exact hx
end Peanlib.CompareTransportExact
#print axioms Peanlib.CompareTransportExact.comparesSwapCF
#print axioms Peanlib.CompareTransportExact.comparesOfSwapCF
#print axioms Peanlib.CompareTransportExact.comparesToSwapCF
#print axioms Peanlib.CompareTransportExact.toDualCF
#print axioms Peanlib.CompareTransportExact.ofDualCF
#print axioms Peanlib.CompareTransportExact.cmpSelfCF
#print axioms Peanlib.CompareTransportExact.ltTagCF
#print axioms Peanlib.CompareTransportExact.gtTagCF
#print axioms Peanlib.CompareTransportExact.eqTagCF
#print axioms Peanlib.CompareTransportExact.eqTagRevCF
#print axioms Peanlib.CompareTransportExact.ltIffCF
#print axioms Peanlib.CompareTransportExact.leIffCF
#print axioms Peanlib.CompareTransportExact.eqIffCF
#print axioms Peanlib.CompareTransportExact.comparesImplCF
