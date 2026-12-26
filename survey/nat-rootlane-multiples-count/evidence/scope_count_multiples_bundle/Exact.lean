import Replay
import MultiplesView
namespace Peanlib.MultiplesExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.MultiplesView
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def countOp (f:Nat→Bool) (x d:Nat) := if f d=true then x+1 else x
theorem foldCountEnd (f:Nat→Bool) (l:List Nat) (v:Nat) : foldScan (countOp f) l v l.length = v+(l.filter f).length := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    change foldScan (countOp f) (a::l) v (l.length+1)=v+((a::l).filter f).length
    rw [foldScanCons]; unfold countOp
    by_cases h:f a=true
    · rw [if_pos h, List.filter_cons_of_pos h]
      change foldScan (countOp f) l (v+1) l.length=v+((l.filter f).length+1)
      exact (ih (v+1)).trans (Nat.add_right_comm v 1 (l.filter f).length)
    · rw [if_neg h,List.filter_cons_of_neg h]
      exact ih v
theorem rangeLen (a n:Nat) : (List.range' a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg (·+1) (ih (a+1))

theorem rangeRead (a n i:Nat) (h:i<n) : readNat (List.range' a n) i=a+i := by
  induction n generalizing a i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      exact (ih (a+1) i (Nat.lt_of_succ_lt_succ h)).trans (divisorRangeUpperEq a i)
theorem intervalCountValue : ∀ N p:Nat, intervalCount N p=N/p := by
  intro N p
  let l := List.range' 1 N
  let F := foldScan (countOp (mTest p)) l 0
  have hlen : l.length=N := rangeLen 1 N
  apply Decidable.byContradiction; intro deny; apply Replay.exportedNegative
  intro app countLaw
  apply tableExists app F (l.length+1)
  intro a ax; apply ax; intro b tf
  have step : ∀ i x y, NLt i l.length → Cell a b i x → Cell a b (i+1) y → NPair (DvdGraphPA p (i+1) → y=x+1) ((DvdGraphPA p (i+1)→False)→y=x) := by
    intro i x y hi cx cy
    have hi' := (nLtIff _ _).mp hi
    have h0 := (nLtIff i (l.length+1)).mpr (Nat.lt_succ_of_lt hi')
    have h1 := (nLtIff (i+1) (l.length+1)).mpr (Nat.succ_lt_succ hi')
    have ex := cellUnique cx (tf i h0)
    have ey := cellUnique cy (tf (i+1) h1)
    rw [ex,ey]
    change NPair (DvdGraphPA p (i+1)→countOp (mTest p) (F i) (readNat l i)=F i+1) ((DvdGraphPA p (i+1)→False)→countOp (mTest p) (F i) (readNat l i)=F i)
    have hr : readNat l i=i+1 := (rangeRead 1 N i (Eq.mp (congrArg (Nat.lt i) hlen) hi')).trans (Nat.add_comm 1 i)
    rw [hr]
    intro k
    apply k
    · intro hd
      have h : mTest p (i+1)=true := @decide_eq_true _ (cleanDvdDec p (i+1)) ((nDvdIff _ _).mp hd)
      unfold countOp; rw [if_pos h]
    · intro hn
      have h : mTest p (i+1)=false := @decide_eq_false _ (cleanDvdDec p (i+1)) (fun hd=>hn ((nDvdIff _ _).mpr hd))
      unfold countOp; rw [if_neg (fun e=>Bool.noConfusion (h.symm.trans e))]
  have h := countLaw p a b l.length (F l.length) (firstCell tf) (lastCell tf) step
  have value := (ndivIff _ _ _).mp h
  have e : F l.length=intervalCount N p := (foldCountEnd _ _ 0).trans (Nat.zero_add _)
  exact deny (e.symm.trans (value.trans (congrArg (fun t=>t/p) hlen)))
theorem shiftFilter (f:Nat→Bool) (a n:Nat) : ((List.range' a n).filter (fun d=>f (d+1))).length=((List.range' (a+1) n).filter f).length := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change ((a::List.range' (a+1) n).filter (fun d=>f (d+1))).length=(((a+1)::List.range' ((a+1)+1) n).filter f).length
    by_cases h:f (a+1)=true
    · rw [@List.filter_cons_of_pos Nat (fun d=>f (d+1)) a _ h,List.filter_cons_of_pos h]; exact congrArg (·+1) (ih (a+1))
    · rw [@List.filter_cons_of_neg Nat (fun d=>f (d+1)) a _ h,List.filter_cons_of_neg h]; exact ih (a+1)
theorem shiftedCountValue : ∀ N p:Nat, shiftedCount N p=N/p := by
  intro N p
  unfold shiftedCount shiftTest
  rw [cleanRangeRange']
  exact (shiftFilter (mTest p) 0 N).trans (intervalCountValue N p)
theorem positiveTestEq (p d:Nat) (hd:d≠0) : positiveTest p d=mTest p d := by
  cases h:cleanDvdDec p d with
  | isTrue H =>
    exact (@decide_eq_true _ (@instDecidableAnd _ _ inferInstance (cleanDvdDec p d)) ⟨hd,H⟩).trans (@decide_eq_true _ (cleanDvdDec p d) H).symm
  | isFalse H =>
    exact (@decide_eq_false _ (@instDecidableAnd _ _ inferInstance (cleanDvdDec p d)) (fun h=>H h.2)).trans (@decide_eq_false _ (cleanDvdDec p d) H).symm
theorem posFilterLength (p:Nat) (l:List Nat) (h:∀ d∈l,d≠0) : (l.filter (positiveTest p)).length=(l.filter (mTest p)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e:=positiveTestEq p a (h a (List.Mem.head _))
    have r:=ih (fun d hd=>h d (List.Mem.tail _ hd))
    by_cases ha:mTest p a=true
    · rw [List.filter_cons_of_pos (e.trans ha),List.filter_cons_of_pos ha]; exact congrArg (·+1) r
    · rw [List.filter_cons_of_neg (fun H=>ha (e.symm.trans H)),List.filter_cons_of_neg ha]; exact r
theorem positiveCountValue : ∀ N p:Nat, positiveCount N p=N/p := by
  intro N p
  unfold positiveCount
  have hRange : List.range (N+1)=0::List.range' 1 N := cleanRangeRange' _
  rw [hRange]
  have hz:positiveTest p 0=false := @decide_eq_false _ (@instDecidableAnd _ _ inferInstance (cleanDvdDec p 0)) (fun h=>h.1 rfl)
  rw [List.filter_cons_of_neg (fun e=>Bool.noConfusion (hz.symm.trans e))]
  have h : ∀ d∈List.range' 1 N,d≠0 := fun d hd hz=>Nat.not_succ_le_zero 0 (Eq.mp (congrArg (Nat.le 1) hz) ((divisorRangeMem _ _ _).mp hd).1)
  exact (posFilterLength p _ h).trans (intervalCountValue N p)
end Peanlib.MultiplesExact
#print axioms Peanlib.MultiplesExact.intervalCountValue
#print axioms Peanlib.MultiplesExact.shiftedCountValue
#print axioms Peanlib.MultiplesExact.positiveCountValue
