import ArchDraft
import Mathlib.Order.SuccPred.Relation
namespace Peanlib.CloudSuccPaths
open Function Order Relation Set
universe u
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {A : Type u} [o : LinearOrder A]
local instance (priority := 3000) paPartial : PartialOrder A := o.toPartialOrder
local instance (priority := 3000) paPreorder : Preorder A := o.toPartialOrder.toPreorder
local instance (priority := 3000) paLE : LE A := o.toPartialOrder.toPreorder.toLE
local instance (priority := 3000) paLT : LT A := o.toPartialOrder.toPreorder.toLT
local instance (priority := 3000) paDecLE : DecidableLE A := o.toDecidableLE
local instance (priority := 3000) paDecLT : DecidableLT A := o.toDecidableLT
private theorem split {a b:A} (h:a≤b) : a=b∨a<b := by
  by_cases hba : b≤a
  · exact Or.inl (le_antisymm h hba)
  · exact Or.inr ((lt_iff_le_not_ge).mpr ⟨h,hba⟩)
private theorem swapClosure {r:A→A→Prop} {a b:A} (h:ReflTransGen (fun a b=>r b a) a b) : ReflTransGen r b a := by
  induction h with
  | refl=>exact .refl
  | tail _ e ih=>exact Relation.ReflTransGen.head e ih
private theorem closureSplit {r:A→A→Prop} {a b:A} (h:ReflTransGen r a b) : b=a∨TransGen r a b := by
  induction h with
  | refl=>exact Or.inl rfl
  | tail _ e ih=>
    obtain q|q:=ih
    · cases q;exact Or.inr (TransGen.single e)
    · exact Or.inr (q.tail e)
private theorem nontrivialClosure {r:A→A→Prop} {a b:A} (h:ReflTransGen r a b) (ne:a≠b) : TransGen r a b :=
  (closureSplit h).elim (fun q=>False.elim (ne q.symm)) id
section Succ
variable [SuccOrder A] [IsSuccArchimedean A]
private theorem pathUp (r:A→A→Prop) {a b:A} (edge:∀ i, a≤i→i<b→ r i (succ i)) (hab:a≤b) : ReflTransGen r a b := by
  revert edge
  refine Peanlib.SuccPredArchDraft.recSucc (P:=fun k _=>(∀ i,a≤i→i<k→ r i (succ i))→ReflTransGen r a k) (fun _=>.refl) ?_ hab
  intro k hak ih h
  have q:=ih (fun i hai hik=>h i hai (lt_of_lt_of_le hik (SuccOrder.le_succ k)))
  obtain e|e:=split (SuccOrder.le_succ k)
  · exact Eq.mp (congrArg (fun j=>ReflTransGen r a j) e) q
  · exact q.tail (h k hak e)
private theorem pathDown (r:A→A→Prop) {a b:A} (edge:∀ i,b≤i→i<a→ r (succ i) i) (hba:b≤a) : ReflTransGen r a b :=
  swapClosure (pathUp (fun x y=>r y x) edge hba)
theorem reflSucc (r:A→A→Prop) {n m:A} (h1:∀ i ∈ Ico n m,r i (succ i)) (h2:∀ i ∈ Ico m n,r (succ i) i) : ReflTransGen r n m :=
  (o.le_total n m).elim (pathUp r (fun i h k=>h1 i ⟨h,k⟩)) (pathDown r (fun i h k=>h2 i ⟨h,k⟩))
theorem transSuccNE (r:A→A→Prop) {n m:A} (h1:∀ i ∈ Ico n m,r i (succ i)) (h2:∀ i ∈ Ico m n,r (succ i) i) (hnm:n≠m) : TransGen r n m :=
  nontrivialClosure (reflSucc r h1 h2) hnm
theorem transSuccRefl (r:A→A→Prop) {n m:A} [rr:Std.Refl r] (h1:∀ i ∈ Ico n m,r i (succ i)) (h2:∀ i ∈ Ico m n,r (succ i) i) : TransGen r n m := by
  by_cases h:n≤m
  · by_cases k:m≤n
    · have e:=le_antisymm h k;subst m;exact TransGen.single (rr.refl n)
    · exact transSuccNE r h1 h2 (fun e=>k (le_of_eq e.symm))
  · exact transSuccNE r h1 h2 (fun e=>h (le_of_eq e))
end Succ
section Pred
variable [PredOrder A] [IsPredArchimedean A]
private theorem pathPredDown (r:A→A→Prop) {a b:A} (edge:∀ i, b<i→i≤a→ r i (pred i)) (hba:b≤a) : ReflTransGen r a b := by
  revert edge
  refine Peanlib.SuccPredArchDraft.recPred (P:=fun k _=>(∀ i,k<i→i≤a→ r i (pred i))→ReflTransGen r a k) (fun _=>.refl) ?_ hba
  intro k hka ih h
  have q:=ih (fun i hki hia=>h i (lt_of_le_of_lt (PredOrder.pred_le k) hki) hia)
  obtain e|e:=split (PredOrder.pred_le k)
  · exact Eq.mp (congrArg (fun j=>ReflTransGen r a j) e.symm) q
  · exact q.tail (h k e hka)
private theorem pathPredUp (r:A→A→Prop) {a b:A} (edge:∀ i,a<i→i≤b→ r (pred i) i) (hab:a≤b) : ReflTransGen r a b :=
  swapClosure (pathPredDown (fun x y=>r y x) edge hab)
theorem reflPred (r:A→A→Prop) {n m:A} (h1:∀ i ∈ Ioc m n,r i (pred i)) (h2:∀ i ∈ Ioc n m,r (pred i) i) : ReflTransGen r n m :=
  (o.le_total m n).elim (pathPredDown r (fun i h k=>h1 i ⟨h,k⟩)) (pathPredUp r (fun i h k=>h2 i ⟨h,k⟩))
theorem transPredNE (r:A→A→Prop) {n m:A} (h1:∀ i ∈ Ioc m n,r i (pred i)) (h2:∀ i ∈ Ioc n m,r (pred i) i) (hnm:n≠m) : TransGen r n m :=
  nontrivialClosure (reflPred r h1 h2) hnm
theorem transPredRefl (r:A→A→Prop) {n m:A} [rr:Std.Refl r] (h1:∀ i ∈ Ioc m n,r i (pred i)) (h2:∀ i ∈ Ioc n m,r (pred i) i) : TransGen r n m := by
  by_cases h:n≤m
  · by_cases k:m≤n
    · have e:=le_antisymm h k;subst m;exact TransGen.single (rr.refl n)
    · exact transPredNE r h1 h2 (fun e=>k (le_of_eq e.symm))
  · exact transPredNE r h1 h2 (fun e=>h (le_of_eq e))
end Pred
end Peanlib.CloudSuccPaths
#print axioms Peanlib.CloudSuccPaths.reflSucc
#print axioms Peanlib.CloudSuccPaths.transSuccNE
#print axioms Peanlib.CloudSuccPaths.transSuccRefl
#print axioms Peanlib.CloudSuccPaths.reflPred
#print axioms Peanlib.CloudSuccPaths.transPredNE
#print axioms Peanlib.CloudSuccPaths.transPredRefl
