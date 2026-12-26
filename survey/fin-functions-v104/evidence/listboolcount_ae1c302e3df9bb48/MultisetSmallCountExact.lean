import MultisetCountClean
import Mathlib.Data.Multiset.Count
namespace Peanlib.MultisetSmallCountExact
open Peanlib.MultisetCountClean Peanlib.ListBoolCount
set_option linter.unusedVariables false
abbrev Cert := Peanlib.ListBoolCount.Cert

def fromList {α:Type u} (l:List α) : Multiset α := Quot.mk _ l

def listCountCF {α:Type u} [DecidableEq α] (a:α) (l:List α) : Nat := l.countP (fun x=>decide (x=a))

theorem coeCountP (c:Cert) {α:Type u} (p:α→Prop) [DecidablePred p] (l:List α) :
    countCF p (fromList l)=l.countP (fun a=>decide (p a)) :=
  by
  have e:=countPartition c (fun a=>decide (p a)) l
  exact cancelRight (e.symm.trans e)

theorem countPZero (c:Cert) {α:Type u} (p:α→Prop) [DecidablePred p] : countCF p (fromList [])=0 :=
  countZero c (fun a=>decide (p a)) [] (fun a h=>False.elim (List.not_mem_nil h))

theorem coeCount (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) :
    countCF (a=·) (fromList l)=listCountCF a l := by
  rw [coeCountP c (a=·)]
  change l.countP (fun x=>decide (a=x))=l.countP (fun x=>decide (x=a))
  exact countCongr (fun x=>decide (a=x)) (fun x=>decide (x=a)) l (fun x _=>by
    by_cases h:a=x
    · rw [decide_eq_true h,decide_eq_true h.symm]
    · rw [decide_eq_false h,decide_eq_false (fun e=>h e.symm)])

theorem countZeroQ (c:Cert) {α:Type u} [DecidableEq α] (a:α) : countCF (a=·) (fromList [])=0 := countPZero c (a=·)

theorem countSingle (c:Cert) {α:Type u} [DecidableEq α] (a b:α) : countCF (a=·) (fromList [b])=(if a=b then 1 else 0) := by
  change ([b]:List α).countP (fun x=>decide (a=x))=_
  rw [countHead,countZero c (fun x=>decide (a=x)) [] (fun x h=>False.elim (List.not_mem_nil h)),Nat.zero_add]
  change (if decide (a=b)=true then 1 else 0) = (if a=b then 1 else 0)
  by_cases h:a=b
  · rw [if_pos h,decide_eq_true h,if_pos rfl]
  · rw [if_neg h,decide_eq_false h,if_neg Bool.noConfusion]

theorem countSingleSelf (c:Cert) {α:Type u} [DecidableEq α] (a:α) : countCF (a=·) (fromList [a])=1 :=
  (countSingle c a a).trans (if_pos rfl)
end Peanlib.MultisetSmallCountExact
#print axioms Peanlib.MultisetSmallCountExact.fromList
#print axioms Peanlib.MultisetSmallCountExact.listCountCF
#print axioms Peanlib.MultisetSmallCountExact.coeCountP
#print axioms Peanlib.MultisetSmallCountExact.countPZero
#print axioms Peanlib.MultisetSmallCountExact.coeCount
#print axioms Peanlib.MultisetSmallCountExact.countZeroQ
#print axioms Peanlib.MultisetSmallCountExact.countSingle
#print axioms Peanlib.MultisetSmallCountExact.countSingleSelf