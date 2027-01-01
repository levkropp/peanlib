import GroupedPort
import Mathlib.Combinatorics.Enumerative.Composition
namespace Peanlib.CloudCompositionSplit
open Peanlib.ScopeListSum
universe u
set_option linter.unusedVariables false
private theorem auxDirect {A:Type u} (l:List A) (n:Nat) (ns:List Nat) :
    l.splitWrtCompositionAux (n::ns)=l.take n::(l.drop n).splitWrtCompositionAux ns := by
  change (List.splitAt.go l l n []).1::(List.splitAt.go l l n []).2.splitWrtCompositionAux ns=_
  rw [rotGoTake l l [] n rfl,rotGoDrop]
  rfl
private theorem auxBridge {A:Type u} (l:List A) (ns:List Nat) : l.splitWrtCompositionAux ns=ns.splitLengths l := by
  induction ns generalizing l with
  | nil=>exact (scopeExact_splitlengths_graph_49c2ca10a7a05fe6 l).symm
  | cons n ns ih =>
    rw [auxDirect,scopeExact_splitlengths_graph_fa225085a9a9388c l ns n,ih]
theorem auxCons {A:Type u} (l:List A) (n:Nat) (ns:List Nat) :
    l.splitWrtCompositionAux (n::ns)=l.take n::(l.drop n).splitWrtCompositionAux ns := by
  rw [auxBridge,scopeExact_splitlengths_graph_fa225085a9a9388c l ns n,←auxBridge]
theorem auxLength {A:Type u} (l:List A) (ns:List Nat) : (l.splitWrtCompositionAux ns).length=ns.length := by
  rw [auxBridge]
  exact splitLengthsLenCF ns l
def sumC (l:List Nat):Nat := l.foldr Nat.add 0
private theorem lenTake {A:Type u} (l:List A) (n:Nat) (h:n≤l.length) : (l.take n).length=n := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>
    cases l with
    | nil=>exact False.elim (Nat.not_succ_le_zero _ h)
    | cons a l=>exact congrArg Nat.succ (ih l (Nat.le_of_succ_le_succ h))
private theorem subtractBound {a b c:Nat} (h:a+b≤c) : b≤c-a := by
  obtain ⟨k,e⟩:=Nat.le.dest h
  have eq:a+(b+k)=c := (Nat.add_assoc a b k).symm.trans e
  rw [←readSub eq]
  exact Nat.le_add_right _ _
theorem auxMapLength {A:Type u} {ns:List Nat} : ∀ {l:List A}, sumC ns≤l.length → (l.splitWrtCompositionAux ns).map List.length=ns := by
  induction ns with
  | nil=>intro l h;rfl
  | cons n ns ih =>
    intro l h
    change n+sumC ns≤l.length at h
    have hn:=Nat.le_trans (Nat.le_add_right n (sumC ns)) h
    have tail:sumC ns≤(l.drop n).length:=by rw [List.length_drop];exact subtractBound h
    rw [auxCons]
    change (l.take n).length::((l.drop n).splitWrtCompositionAux ns).map List.length=n::ns
    rw [lenTake l n hn,ih tail]
theorem auxFlatten {A:Type u} {ns:List Nat} : ∀ {l:List A}, sumC ns=l.length → (l.splitWrtCompositionAux ns).flatten=l := by
  induction ns with
  | nil =>
    intro l h
    cases l with
    | nil=>rfl
    | cons a l=>exact False.elim (Nat.noConfusion h)
  | cons n ns ih =>
    intro l h
    change n+sumC ns=l.length at h
    have tail:sumC ns=(l.drop n).length:=by rw [List.length_drop];exact readSub h
    rw [auxCons]
    change l.take n++((l.drop n).splitWrtCompositionAux ns).flatten=l
    rw [ih tail]
    exact List.take_append_drop n l

private theorem takeDropCF {A:Type u} (l:List A) (n k:Nat) : (l.drop n).take k=(l.take (n+k)).drop n := by
  induction n generalizing l with
  | zero=>rw [Nat.zero_add];rfl
  | succ n ih=>
    cases l with
    | nil=>cases k <;> rfl
    | cons a l=>
      rw [Nat.succ_add]
      exact ih l
private theorem dropDropCF {A:Type u} (l:List A) (n k:Nat) : (l.drop n).drop k=l.drop (n+k) := by
  induction n generalizing l with
  | zero=>rw [Nat.zero_add];rfl
  | succ n ih=>
    cases l with
    | nil=>cases k <;> rfl
    | cons a l=>rw [Nat.succ_add];exact ih l
private theorem auxRead {A:Type u} (l:List A) (ns:List Nat) (i:Nat) (hi:i<ns.length) :
    (l.splitWrtCompositionAux ns).rotGetOpt i=some ((l.take (sumC (ns.take (i+1)))).drop (sumC (ns.take i))) := by
  induction ns generalizing l i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons n ns ih=>
    rw [auxCons]
    cases i with
    | zero=>
      change some (l.take n)=some ((l.take (n+0)).drop 0)
      rw [Nat.add_zero]
      rfl
    | succ i=>
      change ((l.drop n).splitWrtCompositionAux ns).rotGetOpt i =
        some ((l.take (n+sumC (ns.take (i+1)))).drop (n+sumC (ns.take i)))
      rw [ih (l.drop n) i (Nat.le_of_succ_le_succ hi),takeDropCF,dropDropCF]
theorem auxGet {A:Type u} (l:List A) (ns:List Nat) {i:Nat} (hi:i<(l.splitWrtCompositionAux ns).length) :
    (l.splitWrtCompositionAux ns)[i]=(l.take (sumC (ns.take (i+1)))).drop (sumC (ns.take i)) := by
  have h:=auxRead l ns i (auxLength l ns ▸ hi)
  have hsome:=rotGetSome (l.splitWrtCompositionAux ns) i hi
  exact Option.some.inj (hsome.symm.trans h)
end Peanlib.CloudCompositionSplit
#print axioms Peanlib.CloudCompositionSplit.auxCons
#print axioms Peanlib.CloudCompositionSplit.auxLength
#print axioms Peanlib.CloudCompositionSplit.auxMapLength
#print axioms Peanlib.CloudCompositionSplit.auxFlatten

#print axioms Peanlib.CloudCompositionSplit.auxGet
