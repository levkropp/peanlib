import Replay
import DivisorView
namespace Peanlib.AbundancyScaleExact
open Peanlib.ScopeListSum Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev cleanA (n:Nat) := n<properPlainSum n
theorem filterMember (f:Nat→Bool) (l:List Nat) (d:Nat) : d∈l.filter f ↔ d∈l ∧ f d=true := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a l ih =>
    by_cases h : f a=true
    · rw [List.filter_cons_of_pos h]
      constructor
      · intro H
        cases H with
        | head => exact ⟨List.Mem.head _,h⟩
        | tail _ H => exact ⟨List.Mem.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro H
        have hD := H.2
        cases H.1 with
        | head => exact List.Mem.head _
        | tail _ H => exact List.Mem.tail _ (ih.mpr ⟨H,hD⟩)
    · rw [List.filter_cons_of_neg h]
      constructor
      · intro H; exact ⟨List.Mem.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro H
        have hd := H.2
        cases H.1 with
        | head => exact False.elim (h hd)
        | tail _ H => exact ih.mpr ⟨H,hd⟩
theorem filterSorted (f:Nat→Bool) (l:List Nat) (h:l.Pairwise (·<·)) : (l.filter f).Pairwise (·<·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel tail ih =>
    by_cases h : f a=true
    · rw [List.filter_cons_of_pos h]
      exact List.Pairwise.cons (fun d hd=>rel d ((filterMember f l d).mp hd).1) ih
    · rw [List.filter_cons_of_neg h]
      exact ih
theorem foldFilterEnd (f:Nat→Bool) (l:List Nat) (v:Nat) : foldScan (fun x d=>if f d=true then x+d else x) l v l.length = v+sumNat (l.filter f) := by
  induction l generalizing v with
  | nil => exact (Nat.add_zero v).symm
  | cons a l ih =>
    change foldScan (fun x d=>if f d=true then x+d else x) (a::l) v (l.length+1) = v+sumNat ((a::l).filter f)
    rw [foldScanCons]
    by_cases h : f a=true
    · rw [if_pos h,List.filter_cons_of_pos h]
      exact (ih (v+a)).trans (Nat.add_assoc _ _ _)
    · rw [if_neg h,List.filter_cons_of_neg h]
      exact ih v
theorem filterSumLe (app:AppendLaw) (law:FoldMonoLaw) (f:Nat→Bool) (l:List Nat) : sumNat (l.filter f)≤sumNat l := by
  have h := sigmaFoldMono app law (fun x d=>if f d=true then x+d else x) Nat.add l (by
    intro i x y hi h
    by_cases e:f (readNat l i)=true
    · rw [if_pos e]; exact Nat.add_le_add_right h _
    · rw [if_neg e]; exact Nat.le_trans h (Nat.le_add_right _ _))
  rw [foldFilterEnd,foldEndAdd,Nat.zero_add,Nat.zero_add] at h
  exact h
theorem cleanAddMul (a b q:Nat) : (a+b)*q=a*q+b*q :=
  (Nat.mul_comm (a+b) q).trans ((Nat.mul_add q a b).trans (congrArg₂ Nat.add (Nat.mul_comm q a) (Nat.mul_comm q b)))
theorem cleanMulRightComm (a b c:Nat) : (a*b)*c=(a*c)*b :=
  (Peanlib.ScopeListSum.mulAssoc a b c).trans ((congrArg (Nat.mul a) (Nat.mul_comm b c)).trans (Peanlib.ScopeListSum.mulAssoc a c b).symm)
theorem sumScaleMap (q:Nat) (l:List Nat) : sumNat (l.map (fun d=>d*q))=sumNat l*q := by
  induction l with
  | nil => exact (Nat.zero_mul q).symm
  | cons a l ih =>
    change a*q+sumNat (l.map (fun d=>d*q))=(a+sumNat l)*q
    rw [ih,cleanAddMul]
theorem sortedProper (indexOrder:DivPairStrictLaw) (n:Nat) : (properDivisorNatList n).Pairwise (·<·) := divNatFilterPairwise _ _ (divisorRangeStrict indexOrder 1 (n-1))
theorem properScaledMember (bounds:DivScalarBoundsLaw) (n m q d:Nat) (hn:n=m*q) (hq:0<q)
    (hd:d∈(properDivisorNatList m).map (fun v=>v*q)) : d∈properDivisorNatList n := by
  obtain ⟨x,hx,ex⟩ := sigmaMapOrigin (fun v=>v*q) (properDivisorNatList m) hd
  have H := properScalarForward m x hx
  obtain ⟨k,ek⟩ := H.1
  apply properScalarBackward bounds n d
  · refine ⟨k,?_⟩
    exact hn.trans ((congrArg (fun t=>t*q) ek).trans ((cleanMulRightComm x k q).trans (congrArg (·*k) ex.symm)))
  · exact Eq.mpr (congrArg₂ Nat.lt ex hn) (Nat.mul_lt_mul_of_pos_right H.2 hq)
theorem scaledProperBound (app:AppendLaw) (bounds:DivScalarBoundsLaw) (indexOrder:DivPairStrictLaw) (mono:FoldMonoLaw)
    (n m q:Nat) (hn:n=m*q) (hq:0<q) : properPlainSum m*q≤properPlainSum n := by
  let l := (properDivisorNatList m).map (fun d=>d*q)
  let r := properDivisorNatList n
  let f := fun d=>@decide (d∈l) (divListMemDecision d l)
  have lSorted : l.Pairwise (·<·) := pairwiseMapValue _ (pairwiseOnMembers (sortedProper indexOrder m) (fun a b _ _ h=>Nat.mul_lt_mul_of_pos_right h hq))
  have rSorted : r.Pairwise (·<·) := sortedProper indexOrder n
  have eqList : r.filter f=l := by
    apply ascendingNatExt _ _ (filterSorted f r rSorted) lSorted
    intro d
    constructor
    · intro hd
      exact @of_decide_eq_true _ (divListMemDecision d l) ((filterMember f r d).mp hd).2
    · intro hd
      exact (filterMember f r d).mpr ⟨properScaledMember bounds n m q d hn hq hd,@decide_eq_true _ (divListMemDecision d l) hd⟩
  have H := filterSumLe app mono f r
  rw [eqList] at H
  have leftEq : sumNat l=properPlainSum m*q := (sumScaleMap q (properDivisorNatList m)).trans (congrArg (·*q) (sigmaMapIdSum (properDivisorNatList m)).symm)
  have rightEq : sumNat r=properPlainSum n := (sigmaMapIdSum r).symm
  exact Eq.mp (congrArg₂ Nat.le leftEq rightEq) H
theorem abundantOfDvd : ∀ {n m:Nat}, cleanA m → m∣n → n≠0 → cleanA n := by
  intro n m ha hd hn
  obtain ⟨q,e⟩ := hd
  have hq : 0<q := Nat.zero_lt_of_ne_zero (fun z=>hn (e.trans (z.symm ▸ Nat.mul_zero m)))
  apply (nLtIff _ _).mp
  intro deny
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro bounds rest
  apply rest
  intro indexOrder rest
  apply rest
  intro mono law
  exact law m (properPlainSum m) q n (properPlainSum n) e ((nLtIff _ _).mpr ha) ((nLtIff _ _).mpr hq) ((nLeIff _ _).mpr (scaledProperBound app bounds indexOrder mono n m q e hq)) deny
theorem abundantMulLeft : ∀ {n m:Nat}, cleanA n → m≠0 → cleanA (m*n) := by
  intro n m ha hm
  have hn : n≠0 := by intro e; subst n; exact Nat.not_lt_zero _ ha
  exact abundantOfDvd ha ⟨m,Nat.mul_comm m n⟩ (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_of_ne_zero hm) (Nat.zero_lt_of_ne_zero hn)))
end Peanlib.AbundancyScaleExact
#print axioms Peanlib.AbundancyScaleExact.filterMember
#print axioms Peanlib.AbundancyScaleExact.filterSorted
#print axioms Peanlib.AbundancyScaleExact.foldFilterEnd
#print axioms Peanlib.AbundancyScaleExact.filterSumLe
#print axioms Peanlib.AbundancyScaleExact.scaledProperBound
#print axioms Peanlib.AbundancyScaleExact.abundantOfDvd
#print axioms Peanlib.AbundancyScaleExact.abundantMulLeft
