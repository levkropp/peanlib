import FinTypeCardExact
import ListIcoLength
import Mathlib.Order.Interval.Finset.Fin
namespace Peanlib.FinIntervalCard
open Peanlib.FinTypeCardExact
open Peanlib.ListUnitShape
open Peanlib.ListIcoLength

theorem rangeBound (a k n:Nat) (h:a+k≤n) : ∀ i∈List.range' a k,i<n := by
  induction k generalizing a with
  | zero=>intro i hi;exact False.elim (nomatch hi)
  | succ k ih=>
    intro i hi
    change i∈a::List.range' (a+1) k at hi
    cases hi with
    | head=>exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right a k)) h
    | tail _ hi=>exact ih (a+1) (by rw [Nat.add_right_comm];exact h) i hi

theorem subZero {x y:Nat} (h:x≤y) : x-y=0 := by
  induction x generalizing y with
  | zero=>exact Nat.zero_sub _
  | succ x ih=>
    cases y with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y=>exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))
theorem undo (x z:Nat) : x+z-x=z := by
  induction x with
  | zero=>exact Nat.zero_add z
  | succ x ih=>exact (congrArg (fun a=>a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)
theorem addSub {x y:Nat} (h:x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩:=Nat.le.dest h
  have f:z=y-x := (undo x z).symm.trans (congrArg (fun a=>a-x) e)
  exact (congrArg (Nat.add x) f).symm.trans e
theorem spanBound (a b n:Nat) (ha:a≤n) (hb:b≤n) : a+(b-a)≤n := by
  by_cases h:a≤b
  · exact (addSub h).symm ▸ hb
  · rw [subZero (Nat.le_of_lt (Nat.lt_of_not_ge h)),Nat.add_zero]
    exact ha

def rangeFin (a k n:Nat) (h:a+k≤n) : List (Fin n) := (List.range' a k).pmap (fun i hi=>⟨i,hi⟩) (rangeBound a k n h)

theorem rangeCard (c:Cert) (a k n:Nat) (h:a+k≤n) : (rangeFin a k n h).length=k :=
  (pmapLen _ _ _).trans ((rangeShape a k).trans (unitIdentity (sumCert c) k))

def icc {n} (a b:Fin n) := rangeFin a.val (b.val+1-a.val) n (spanBound _ _ _ (Nat.le_of_lt a.isLt) b.isLt)
def ico {n} (a b:Fin n) := rangeFin a.val (b.val-a.val) n (spanBound _ _ _ (Nat.le_of_lt a.isLt) (Nat.le_of_lt b.isLt))
def ioc {n} (a b:Fin n) := rangeFin (a.val+1) (b.val-a.val) n (by have h:=spanBound (a.val+1) (b.val+1) n a.isLt b.isLt; rw [Nat.succ_sub_succ_eq_sub] at h; exact h)
def ioo {n} (a b:Fin n) := rangeFin (a.val+1) (b.val-a.val-1) n (spanBound (a.val+1) b.val n a.isLt (Nat.le_of_lt b.isLt))

theorem iccCard (c:Cert) {n} (a b:Fin n) : (icc a b).length=b.val+1-a.val := rangeCard c _ _ _ _
theorem icoCard (c:Cert) {n} (a b:Fin n) : (ico a b).length=b.val-a.val := rangeCard c _ _ _ _
theorem iocCard (c:Cert) {n} (a b:Fin n) : (ioc a b).length=b.val-a.val := rangeCard c _ _ _ _
theorem iooCard (c:Cert) {n} (a b:Fin n) : (ioo a b).length=b.val-a.val-1 := rangeCard c _ _ _ _
def minFin {n} (a b:Fin n) : Fin n := ⟨Nat.min a.val b.val, by
  change (if a.val≤b.val then a.val else b.val)<n
  by_cases h:a.val≤b.val
  · rw [if_pos h]; exact a.isLt
  · rw [if_neg h]; exact b.isLt⟩
def maxFin {n} (a b:Fin n) : Fin n := ⟨Nat.max a.val b.val, by
  change (if a.val≤b.val then b.val else a.val)<n
  by_cases h:a.val≤b.val
  · rw [if_pos h]; exact b.isLt
  · rw [if_neg h]; exact a.isLt⟩
def unordered {n} (a b:Fin n) := icc (minFin a b) (maxFin a b)
theorem absDiff (a b:Nat) : (Int.subNatNat b a).natAbs=if a≤b then b-a else a-b := by
  by_cases h:a≤b
  · unfold Int.subNatNat
    rw [subZero h,if_pos h]
    rfl
  · rw [if_neg h]
    have hn:a-b≠0 := fun e=>h (by
      have he:=addSub (Nat.le_of_lt (Nat.lt_of_not_ge h));rw [e,Nat.add_zero] at he;exact he ▸ Nat.le_refl _)
    unfold Int.subNatNat
    cases e:a-b with
    | zero=>exact False.elim (hn e)
    | succ k=>rfl

theorem intSub (a b:Nat) : (b:Int)-(a:Int)=Int.subNatNat b a := by
  cases a with
  | zero=>unfold Int.subNatNat; rw [Nat.zero_sub]; exact (congrArg Int.ofNat (Nat.add_zero b)).trans (congrArg Int.ofNat (Nat.sub_zero b)).symm
  | succ a=>rfl

theorem unorderedCard (c:Cert) {n} (a b:Fin n) : (unordered a b).length=((b.val:Int)-(a.val:Int)).natAbs+1 := by
  have he:=iccCard c (minFin a b) (maxFin a b)
  change (unordered a b).length=(Nat.max a.val b.val+1)-Nat.min a.val b.val at he
  rw [intSub]
  rw [he,absDiff]
  change ((if a.val≤b.val then b.val else a.val)+1)-(if a.val≤b.val then a.val else b.val)=_
  by_cases h:a.val≤b.val
  · rw [if_pos h,if_pos h,if_pos h]
    have e:=addSub h
    exact (congrArg (fun t=>t+1-a.val) e.symm).trans ((congrArg (fun t=>t-a.val) (Nat.add_assoc _ _ _)).trans (undo a.val ((b.val-a.val)+1)))
  · rw [if_neg h,if_neg h,if_neg h]
    have e:=addSub (Nat.le_of_lt (Nat.lt_of_not_ge h))
    exact (congrArg (fun t=>t+1-b.val) e.symm).trans ((congrArg (fun t=>t-b.val) (Nat.add_assoc _ _ _)).trans (undo b.val ((a.val-b.val)+1)))
end Peanlib.FinIntervalCard
#print axioms Peanlib.FinIntervalCard.rangeBound
#print axioms Peanlib.FinIntervalCard.subZero
#print axioms Peanlib.FinIntervalCard.undo
#print axioms Peanlib.FinIntervalCard.addSub
#print axioms Peanlib.FinIntervalCard.spanBound
#print axioms Peanlib.FinIntervalCard.rangeFin
#print axioms Peanlib.FinIntervalCard.rangeCard
#print axioms Peanlib.FinIntervalCard.icc
#print axioms Peanlib.FinIntervalCard.ico
#print axioms Peanlib.FinIntervalCard.ioc
#print axioms Peanlib.FinIntervalCard.ioo
#print axioms Peanlib.FinIntervalCard.iccCard
#print axioms Peanlib.FinIntervalCard.icoCard
#print axioms Peanlib.FinIntervalCard.iocCard
#print axioms Peanlib.FinIntervalCard.iooCard
#print axioms Peanlib.FinIntervalCard.minFin
#print axioms Peanlib.FinIntervalCard.maxFin
#print axioms Peanlib.FinIntervalCard.unordered
#print axioms Peanlib.FinIntervalCard.absDiff
#print axioms Peanlib.FinIntervalCard.intSub
#print axioms Peanlib.FinIntervalCard.unorderedCard