import TakeBoundaryExact
import Mathlib.Data.List.Map2
namespace Peanlib.ListMap2Exact
open Peanlib.NatRangeExact Peanlib.TakeBoundaryExact Peanlib.ListUnitShape Peanlib.FinCountClean
theorem zipShape {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (as:List α) (bs:List β) : (List.zipWith f as bs).length=tally unit (Nat.min as.length bs.length) := by
  induction as generalizing bs with
  | nil=>cases bs with | nil=>rfl | cons b bs=>exact congrArg (tally unit) (show Nat.min 0 (bs.length+1)=0 from Nat.min_eq_left (Nat.zero_le _)).symm
  | cons a as ih=>cases bs with
    | nil=>exact congrArg (tally unit) (minRight (Nat.zero_le (as.length+1))).symm
    | cons b bs=>change (List.zipWith f as bs).length+1=tally unit (Nat.min (as.length+1) (bs.length+1)); rw [minSucc,ih];rfl
theorem zipLen (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (as:List α) (bs:List β) : (List.zipWith f as bs).length=Nat.min as.length bs.length :=
  (zipShape f as bs).trans (unitIdentity (sumCert c) _)
theorem leftFull {α:Type u} {β:Type v} {γ:Type w} (f:α→Option β→γ) (as:List α) (bs:List β)
    (h:(List.zipWith (fun a b=>f a (some b)) as bs).length=as.length) : List.map₂Left f as bs=List.zipWith (fun a b=>f a (some b)) as bs := by
  induction as generalizing bs with
  | nil=>cases bs <;> rfl
  | cons a as ih=>cases bs with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b bs=>exact congrArg (List.cons (f a (some b))) (ih bs (Nat.succ.inj h))
theorem rightFull {α:Type u} {β:Type v} {γ:Type w} (f:Option α→β→γ) (as:List α) (bs:List β)
    (h:(List.zipWith (fun a b=>f (some a) b) as bs).length=bs.length) : List.map₂Right f as bs=List.zipWith (fun a b=>f (some a) b) as bs := by
  induction bs generalizing as with
  | nil=>cases as <;> rfl
  | cons b bs ih=>cases as with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons a as=>exact congrArg (List.cons (f (some a) b)) (ih as (Nat.succ.inj h))
theorem left (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} (f:α→Option β→γ) (as:List α) (bs:List β) (h:as.length≤bs.length) :
    List.map₂Left f as bs=List.zipWith (fun a b=>f a (some b)) as bs := leftFull f as bs ((zipLen c _ as bs).trans (Nat.min_eq_left h))
theorem right (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} (f:Option α→β→γ) (as:List α) (bs:List β) (h:bs.length≤as.length) :
    List.map₂Right f as bs=List.zipWith (fun a b=>f (some a) b) as bs := rightFull f as bs ((zipLen c _ as bs).trans (minRight h))
end Peanlib.ListMap2Exact
#print axioms Peanlib.ListMap2Exact.zipLen
#print axioms Peanlib.ListMap2Exact.left
#print axioms Peanlib.ListMap2Exact.right
