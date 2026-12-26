import TakeBoundaryExact
import Mathlib.Data.List.DropRight
namespace Peanlib.ListDropRightExact
open Peanlib.TakeBoundaryExact Peanlib.NatRangeExact Peanlib.ReplicateExact
theorem takeFull (c:RangeCert) {α:Type u} (l:List α) : l.take l.length=l := (takeSelf c l _).mpr (Nat.le_refl _)
theorem zeroLength {α:Type u} {l:List α} (h:l.length=0) : l=[] := by cases l with | nil=>rfl | cons _ _=>cases h
theorem rdropZero (c:RangeCert) {α:Type u} (l:List α) : l.rdrop 0=l := takeFull c l
theorem rtakeZero (c:RangeCert) {α:Type u} (l:List α) : l.rtake 0=[] := zeroLength (by change (l.drop (l.length-0)).length=0; rw [dropLen c,Nat.sub_zero,Nat.sub_self])
theorem takeAppAdd {α:Type u} (l r:List α) (k:Nat) : (l++r).take (l.length+k)=l.take l.length++r.take k := by
  induction l with
  | nil=>change r.take (0+k)=r.take k;rw [Nat.zero_add]
  | cons a l ih=>change (a::(l++r)).take ((l.length+1)+k)=a::(l.take l.length++r.take k); rw [Nat.succ_add]; exact congrArg (List.cons a) ih

theorem subApp {a b k:Nat} (h:k≤b) : a+b-k=a+(b-k) := by
  induction k generalizing b with
  | zero=>rfl
  | succ k ih=>cases b with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b=>change (a+b+1)-(k+1)=a+((b+1)-(k+1));rw [Nat.succ_sub_succ,Nat.succ_sub_succ];exact ih (Nat.le_of_succ_le_succ h)
theorem cancelApp (a b:Nat) : a+b-b=a := by
  rw [subApp (Nat.le_refl b),Nat.sub_self,Nat.add_zero]
theorem rdropAppend (c:RangeCert) {α:Type u} (l r:List α) : (l++r).rdrop r.length=l := by
  unfold List.rdrop
  rw [appendLen,cancelApp]
  exact ((takeLeft c l r l.length).mpr (Or.inr (Nat.le_refl _))).trans (takeFull c l)
theorem rdropAppendLe (c:RangeCert) {α:Type u} (l r:List α) (k:Nat) (hk:k≤r.length) : (l++r).rdrop k=l++r.rdrop k := by
  unfold List.rdrop
  rw [appendLen,subApp hk]
  exact (takeAppAdd l r (r.length-k)).trans (congrArg (fun x=>x++r.take (r.length-k)) (takeFull c l))
theorem takeTake {α:Type u} (l:List α) (m n:Nat) : (l.take m).take n=l.take (Nat.min n m) := by
  induction n generalizing m l with
  | zero=>rfl
  | succ n ih=>cases m with
    | zero=>rw [minRight (Nat.zero_le (n+1))];rfl
    | succ m=>rw [minSucc];cases l with | nil=>rfl | cons a l=>exact congrArg (List.cons a) (ih l m)
theorem subLe (m n:Nat) : m-n≤m := by
  induction n generalizing m with
  | zero=>exact Nat.le_refl _
  | succ n ih=>cases m with | zero=>rw [Nat.zero_sub] | succ m=>rw [Nat.succ_sub_succ]; exact Nat.le_trans (ih m) (Nat.le_succ _)
theorem subSub (m i j:Nat) : m-i-j=m-(i+j) := by
  induction j generalizing m i with
  | zero=>rfl
  | succ j ih=>rw [Nat.add_succ]; exact congrArg Nat.pred (ih m i)
theorem rdropAdd (c:RangeCert) {α:Type u} (l:List α) (i j:Nat) : (l.rdrop i).rdrop j=l.rdrop (i+j) := by
  unfold List.rdrop
  rw [takeLen c]; have e : Nat.min (l.length-i) l.length=l.length-i := Nat.min_eq_left (subLe l.length i); rw [e,takeTake]
  have e2 : Nat.min (l.length-i-j) (l.length-i)=l.length-i-j := Nat.min_eq_left (subLe (l.length-i) j); rw [e2,subSub]
theorem rdropAppendAdd (c:RangeCert) {α:Type u} (l r:List α) (k:Nat) : (l++r).rdrop (r.length+k)=l.rdrop k := by
  rw [← rdropAdd c,rdropAppend c]
theorem rdropConcat (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (x:α) : (l++[x]).rdrop (n+1)=l.rdrop n := by
  unfold List.rdrop
  rw [appendLen]
  change (l++[x]).take ((l.length+1)-(n+1))=l.take (l.length-n)
  rw [Nat.succ_sub_succ]
  exact (takeLeft c l [x] _).mpr (Or.inr (subLe _ _))
end Peanlib.ListDropRightExact
#print axioms Peanlib.ListDropRightExact.rdropZero
#print axioms Peanlib.ListDropRightExact.rtakeZero
#print axioms Peanlib.ListDropRightExact.rdropAppend
#print axioms Peanlib.ListDropRightExact.rdropAppendLe
#print axioms Peanlib.ListDropRightExact.rdropAdd
#print axioms Peanlib.ListDropRightExact.rdropAppendAdd
#print axioms Peanlib.ListDropRightExact.rdropConcat
