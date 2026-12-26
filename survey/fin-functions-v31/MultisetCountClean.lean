import ListBoolCount
import Mathlib.Data.Multiset.Count
namespace Peanlib.MultisetCountClean
open Peanlib.ListBoolCount
theorem permLength {α:Type u} {l r:List α} (h:List.Perm l r) : l.length=r.length := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg Nat.succ ih
  | swap a b l => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def cardCF {α:Type u} (s:Multiset α) : Nat := Quot.liftOn s List.length (fun _ _ h=>permLength h)
theorem countHead {α:Type u} (p:α→Bool) (a:α) (l:List α) :
    (a::l).countP p=l.countP p+bit p a := by
  rw [countTally p (a::l),countTally p l]
  exact (tallyCons p a l l.length).trans (Nat.add_comm _ _)
theorem permCount {α:Type u} (p:α→Bool) {l r:List α} (h:List.Perm l r) : l.countP p=r.countP p := by
  induction h with
  | nil => rfl
  | cons a h ih => exact (countHead p a _).trans ((congrArg (fun z=>z+bit p a) ih).trans (countHead p a _).symm)
  | swap a b l =>
    rw [countHead,countHead,countHead,countHead]
    exact Nat.add_right_comm _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def countCF {α:Type u} (p:α→Prop) [DecidablePred p] (s:Multiset α) : Nat :=
  Quot.liftOn s (List.countP (fun a=>decide (p a))) (fun _ _ h=>permCount (fun a=>decide (p a)) h)
theorem filterCount {α:Type u} (p:α→Bool) (l:List α) : (l.filter p).length=l.countP p :=
  (filterTally p l).trans (countTally p l).symm
theorem countPartition (cert:Cert) {α:Type u} (p:α→Bool) (l:List α) :
    l.length=l.countP p+l.countP (fun x=>!p x) :=
  (partition cert l p).trans ((congrArg (fun z=>z+(l.filter (fun x=>!p x)).length) (filterCount p l)).trans
    (congrArg (Nat.add (l.countP p)) (filterCount (fun x=>!p x) l)))
theorem countCongr {α:Type u} (p q:α→Bool) (l:List α) (h:∀ a∈l,p a=q a) : l.countP p=l.countP q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [countHead,countHead,ih (fun b hb=>h b (.tail _ hb))]
    exact congrArg (Nat.add (l.countP q)) (congrArg (fun b=>if b=true then 1 else 0) (h a (.head _)))
theorem decideNot (p:Prop) [Decidable p] : decide (¬p)=!decide p := by
  by_cases h:p
  · rw [decide_eq_true h,decide_eq_false (fun hn=>hn h)]; rfl
  · rw [decide_eq_false h,decide_eq_true h]; rfl
theorem cancelRight {a b c:Nat} (h:a+c=b+c) : a=b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)
theorem countZero (cert:Cert) {α:Type u} (p:α→Bool) (l:List α) (h:∀ a∈l,p a=false) : l.countP p=0 := by
  have e := countPartition cert p l
  have hf := fullEq cert (fun x=>!p x) l (fun a ha=>show (!p a)=true from congrArg Bool.not (h a ha))
  rw [hf] at e
  exact cancelRight (e.symm.trans (Nat.zero_add _).symm)
theorem bound (cert:Cert) {α:Type u} (p:α→Prop) [DecidablePred p] (s:Multiset α) : countCF p s≤cardCF s :=
  Quot.inductionOn s (fun l=>countBound cert (fun a=>decide (p a)) l)
theorem partitionCF (cert:Cert) {α:Type u} (p:α→Prop) [DecidablePred p] (s:Multiset α) :
    cardCF s=countCF p s+countCF (fun x=>¬p x) s := by
  refine Quot.inductionOn s ?_
  intro l
  change l.length=l.countP (fun x=>decide (p x))+l.countP (fun x=>decide (¬p x))
  exact (countPartition cert (fun x=>decide (p x)) l).trans (congrArg (Nat.add _) (countCongr (fun x=>!decide (p x)) (fun x=>decide (¬p x)) l (fun a _=>(decideNot (p a)).symm)))
theorem countTrue (cert:Cert) {α:Type u} (s:Multiset α) : countCF (fun _=>True) s=cardCF s :=
  Quot.inductionOn s (fun l=>fullEq cert (fun _=>true) l (fun _ _=>rfl))
theorem countFalse (cert:Cert) {α:Type u} (s:Multiset α) : countCF (fun _=>False) s=0 :=
  Quot.inductionOn s (fun l=>countZero cert (fun _=>false) l (fun _ _=>rfl))
theorem elemBound (cert:Cert) {α:Type u} [DecidableEq α] (a:α) (s:Multiset α) : countCF (a=·) s≤cardCF s := bound cert (a=·) s
end Peanlib.MultisetCountClean
#print axioms Peanlib.MultisetCountClean.permLength
#print axioms Peanlib.MultisetCountClean.cardCF
#print axioms Peanlib.MultisetCountClean.countHead
#print axioms Peanlib.MultisetCountClean.permCount
#print axioms Peanlib.MultisetCountClean.countCF
#print axioms Peanlib.MultisetCountClean.filterCount
#print axioms Peanlib.MultisetCountClean.countPartition
#print axioms Peanlib.MultisetCountClean.countCongr
#print axioms Peanlib.MultisetCountClean.decideNot
#print axioms Peanlib.MultisetCountClean.countZero
#print axioms Peanlib.MultisetCountClean.bound
#print axioms Peanlib.MultisetCountClean.partitionCF
#print axioms Peanlib.MultisetCountClean.countTrue
#print axioms Peanlib.MultisetCountClean.countFalse
#print axioms Peanlib.MultisetCountClean.elemBound

#print axioms Peanlib.MultisetCountClean.cancelRight

open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let levels := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `Multiset.card levels) (mkConst `Peanlib.MultisetCountClean.cardCF levels) | throwError "card clone mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Multiset.countP levels) (mkConst `Peanlib.MultisetCountClean.countCF levels) | throwError "countP clone mismatch"
  IO.println "kernel Multiset count/card definitional identity"
