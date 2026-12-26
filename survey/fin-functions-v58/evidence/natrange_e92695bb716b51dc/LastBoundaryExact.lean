import TakeBoundaryExact
import ListLengthExact
import Mathlib.Data.List.Basic
namespace Peanlib.LastBoundaryExact
open Peanlib.NatRangeExact Peanlib.ReplicateExact Peanlib.TakeBoundaryExact

theorem subSelf (n:Nat) : n-n=0 := by
  induction n with | zero=>rfl | succ n ih=>exact (Nat.succ_sub_succ n n).trans ih

theorem lastLt {α:Type u} (l:List α) (h:l≠[]) : l.length-1<l.length := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>change l.length+1-1<l.length+1;rw [Nat.add_one_sub_one];exact Nat.lt_succ_self _

theorem lastIndex {α:Type u} (l:List α) (h:l≠[]) : l.get ⟨l.length-1,lastLt l h⟩=l.getLast h := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact ih (fun e=>nomatch e)

theorem lastDrop (c:RangeCert) {α:Type u} (l:List α) (h:l≠[]) : l.drop (l.length-1)=[l.getLast h] := by
  have e:l.length-1+1=l.length := by
    cases l with
    | nil=>exact False.elim (h rfl)
    | cons a l=>change l.length+1-1+1=l.length+1;rw [Nat.add_one_sub_one]
  have emp:(l.drop l.length)=[] := Peanlib.ListLengthExact.lenNil _ ((dropLen c l l.length).trans (subSelf l.length))
  have hg:=dropGet c l (l.length-1) (lastLt l h)
  rw [e,emp,lastIndex l h] at hg
  exact hg.symm

theorem dropDrop {α:Type u} (l:List α) (m n:Nat) : (l.drop m).drop n=l.drop (m+n) := by
  induction m generalizing l with
  | zero=>rw [Nat.zero_add];rfl
  | succ m ih=>
    cases l with
    | nil=>cases n <;> rfl
    | cons a l=>
      rw [Nat.succ_add]
      exact ih l

theorem dropPrefix {α:Type u} (l r:List α) : (l++r).drop l.length=r := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact ih

theorem appendNonempty {α:Type u} (l r:List α) (h:r≠[]) : l++r≠[] := by
  cases l with | nil=>exact h | cons a l=>intro e;nomatch e

theorem appendLast (c:RangeCert) {α:Type u} (l r:List α) (h:r≠[]) : (l++r).getLast (appendNonempty l r h)=r.getLast h := by
  have he:(l++r).length-1=l.length+(r.length-1) := by
    rw [appendLen]
    cases r with
    | nil=>exact False.elim (h rfl)
    | cons b r=>change l.length+(r.length+1)-1=l.length+(r.length+1-1)
                rw [←Nat.add_assoc,Nat.add_one_sub_one,Nat.add_one_sub_one]
  have hd:(l++r).drop ((l++r).length-1)=r.drop (r.length-1) := by rw [he,←dropDrop,dropPrefix]
  have eq: [(l++r).getLast (appendNonempty l r h)]=[r.getLast h] := (lastDrop c (l++r) _).symm.trans (hd.trans (lastDrop c r h))
  exact (List.cons.inj eq).1

theorem appendSingleton (c:RangeCert) {α:Type u} (l:List α) (a:α) : (l++[a]).getLast (appendNonempty l [a] (fun e=>nomatch e))=a :=
  appendLast c l [a] (fun e=>nomatch e)

theorem dropLastTake {α:Type u} (l:List α) : l.dropLast=l.take (l.length-1) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact congrArg (List.cons a) ih

theorem takeDropAppend {α:Type u} (l:List α) (n:Nat) : l.take n++l.drop n=l := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>cases l with | nil=>rfl | cons a l=>exact congrArg (List.cons a) (ih l)

theorem dropLastAppend (c:RangeCert) {α:Type u} (l:List α) (h:l≠[]) : l.dropLast++[l.getLast h]=l := by
  rw [dropLastTake,←lastDrop c l h];exact takeDropAppend l (l.length-1)

theorem lastQEq {α:Type u} (l:List α) (h:l≠[]) : l.getLast?=some (l.getLast h) := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>cases l with | nil=>rfl | cons b l=>exact ih (fun e=>nomatch e)

theorem lastQMem {α:Type u} (l:List α) (a:α) (h:a∈l.getLast?) : ∃ hn:l≠[],a=l.getLast hn := by
  have hn:l≠[] := fun e=>by subst l;nomatch h
  refine ⟨hn,?_⟩
  rw [lastQEq l hn] at h;cases h;rfl

theorem dropLastAppendQ (c:RangeCert) {α:Type u} (l:List α) (a:α) (h:a∈l.getLast?) : l.dropLast++[a]=l := by
  obtain ⟨hn,e⟩:=lastQMem l a h
  rw [e];exact dropLastAppend c l hn

theorem lastQAppend (c:RangeCert) {α:Type u} (l r:List α) (h:r≠[]) : (l++r).getLast?=r.getLast? := by
  rw [lastQEq (l++r) (appendNonempty l r h),lastQEq r h,appendLast c l r h]

theorem lastQAppendCons (c:RangeCert) {α:Type u} (l:List α) (a:α) (r:List α) : (l++a::r).getLast?=(a::r).getLast? := lastQAppend c l (a::r) (fun e=>nomatch e)

theorem memLastQAppend (c:RangeCert) {α:Type u} (l r:List α) (a:α) (h:a∈r.getLast?) : a∈(l++r).getLast? := by
  obtain ⟨hn,_⟩:=lastQMem r a h
  rw [lastQAppend c l r hn];exact h

theorem memDropLast (c:RangeCert) {α:Type u} (l:List α) (a:α) (h:a∈l) (hne:a≠l.getLast (fun e=>by subst l;nomatch h)) : a∈l.dropLast := by
  have hn:l≠[]:=fun e=>by subst l;nomatch h
  have hm:=Eq.mpr (congrArg (fun t=>a∈t) (dropLastAppend c l hn)) h
  cases appendMem _ _ _ hm with
  | inl h=>exact h
  | inr h=>cases h with | head=>exact False.elim (hne rfl) | tail _ h=>exact False.elim (nomatch h)

theorem memDropLastQ (c:RangeCert) {α:Type u} (l:List α) (a:α) (h:a∈l) (hne:some a≠l.getLast?) : a∈l.dropLast := by
  have hn:l≠[]:=fun e=>by subst l;nomatch h
  apply memDropLast c l a h
  intro e
  apply hne
  rw [lastQEq l hn,e]
theorem concatAppend {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by induction l with | nil=>rfl | cons b l ih=>exact congrArg (List.cons b) ih

theorem concatNonempty {α:Type u} (l:List α) (a:α) : l.concat a≠[] := fun e=>appendNonempty l [a] (fun h=>nomatch h) ((concatAppend l a).symm.trans e)

theorem lastCongr {α:Type u} {l r:List α} (hl:l≠[]) (hr:r≠[]) (e:l=r) : l.getLast hl=r.getLast hr := by subst r;rfl

theorem concatLast (c:RangeCert) {α:Type u} (l:List α) (a:α) : (l.concat a).getLast (concatNonempty l a)=a := by
  exact (lastCongr (concatNonempty l a) (appendNonempty l [a] (fun h=>nomatch h)) (concatAppend l a)).trans (appendSingleton c l a)
theorem lastDEq {α:Type u} (l:List α) (d:α) (h:l≠[]) : l.getLastD d=l.getLast h := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl

theorem memDropLastD (c:RangeCert) {α:Type u} (l:List α) (a d:α) (h:a∈l) (hne:a≠l.getLastD d) : a∈l.dropLast := by
  have hn:l≠[]:=fun e=>by subst l;nomatch h
  apply memDropLast c l a h
  intro e;exact hne (e.trans (lastDEq l d hn).symm)
end Peanlib.LastBoundaryExact
#print axioms Peanlib.LastBoundaryExact.subSelf
#print axioms Peanlib.LastBoundaryExact.lastLt
#print axioms Peanlib.LastBoundaryExact.lastIndex
#print axioms Peanlib.LastBoundaryExact.lastDrop
#print axioms Peanlib.LastBoundaryExact.dropDrop
#print axioms Peanlib.LastBoundaryExact.dropPrefix
#print axioms Peanlib.LastBoundaryExact.appendNonempty
#print axioms Peanlib.LastBoundaryExact.appendLast
#print axioms Peanlib.LastBoundaryExact.appendSingleton
#print axioms Peanlib.LastBoundaryExact.dropLastTake
#print axioms Peanlib.LastBoundaryExact.takeDropAppend
#print axioms Peanlib.LastBoundaryExact.dropLastAppend
#print axioms Peanlib.LastBoundaryExact.lastQEq
#print axioms Peanlib.LastBoundaryExact.lastQMem
#print axioms Peanlib.LastBoundaryExact.dropLastAppendQ
#print axioms Peanlib.LastBoundaryExact.lastQAppend
#print axioms Peanlib.LastBoundaryExact.lastQAppendCons
#print axioms Peanlib.LastBoundaryExact.memLastQAppend
#print axioms Peanlib.LastBoundaryExact.memDropLast
#print axioms Peanlib.LastBoundaryExact.memDropLastQ
#print axioms Peanlib.LastBoundaryExact.concatAppend
#print axioms Peanlib.LastBoundaryExact.concatNonempty
#print axioms Peanlib.LastBoundaryExact.lastCongr
#print axioms Peanlib.LastBoundaryExact.concatLast
#print axioms Peanlib.LastBoundaryExact.lastDEq
#print axioms Peanlib.LastBoundaryExact.memDropLastD