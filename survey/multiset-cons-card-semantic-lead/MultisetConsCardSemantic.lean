import Replay
import Mathlib.Data.Multiset.ZeroCons
namespace Peanlib.MultisetConsCardSemantic
universe u
set_option linter.unusedVariables false

theorem permLength {α:Type u} {l r:List α} (h:List.Perm l r) : l.length=r.length := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg Nat.succ ih
  | swap a b l => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def scalarCardCF {α:Type u} (s:Multiset α) : Nat := Quot.liftOn s List.length (fun _ _ h=>permLength h)
def consCardCF {α:Type u} (a:α) (s:Multiset α) : Nat :=
  Quot.liftOn s (fun l=>1+l.length) (fun _ _ h=>congrArg (Nat.add 1) (permLength h))

def RawConsCard : Prop := ∀ {α:Type u} (a:α) (s:Multiset α), Multiset.card (a ::ₘ s)=Multiset.card s+1
def CodedConsCard : Prop := ∀ {α:Type u} (a:α) (s:Multiset α), consCardCF a s=scalarCardCF s+1

theorem codedTarget : CodedConsCard.{u} := by
  intro α a s
  exact Quot.inductionOn s (fun l=>Replay.exportedNegative l.length)

theorem realizeScalar {α:Type u} (s:Multiset α) : Multiset.card s=scalarCardCF s := Quot.inductionOn s (fun _=>rfl)
theorem realizeCons {α:Type u} (a:α) (s:Multiset α) : Multiset.card (a ::ₘ s)=consCardCF a s :=
  Quot.inductionOn s (fun l=>(Replay.exportedNegative l.length).symm)

theorem rawToCoded : RawConsCard.{u} → CodedConsCard.{u} := by
  intro h α a s
  exact (realizeCons a s).symm.trans ((h a s).trans (congrArg (fun x=>x+1) (realizeScalar s)))

theorem codedToRaw : CodedConsCard.{u} → RawConsCard.{u} := by
  intro h α a s
  exact (realizeCons a s).trans ((h a s).trans (congrArg (fun x=>x+1) (realizeScalar s).symm))

theorem closedSemanticEquivalence : RawConsCard.{u} ↔ CodedConsCard.{u} := ⟨rawToCoded,codedToRaw⟩
end Peanlib.MultisetConsCardSemantic
#print axioms Peanlib.MultisetConsCardSemantic.permLength
#print axioms Peanlib.MultisetConsCardSemantic.scalarCardCF
#print axioms Peanlib.MultisetConsCardSemantic.consCardCF
#print axioms Peanlib.MultisetConsCardSemantic.codedTarget
#print axioms Peanlib.MultisetConsCardSemantic.realizeScalar
#print axioms Peanlib.MultisetConsCardSemantic.realizeCons
#print axioms Peanlib.MultisetConsCardSemantic.rawToCoded
#print axioms Peanlib.MultisetConsCardSemantic.codedToRaw
#print axioms Peanlib.MultisetConsCardSemantic.closedSemanticEquivalence