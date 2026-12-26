import FinIntervalCard
namespace Peanlib.NatIntervalExact
open Peanlib.FinTypeCardExact Peanlib.FinIntervalCard Peanlib.ListIcoLength Peanlib.ListUnitShape

theorem len (c:Cert) (a k:Nat) : (List.range' a k).length=k := (rangeShape a k).trans (unitIdentity (sumCert c) k)
theorem unorderedCard (c:Cert) (a b:Nat) : (List.range' (Nat.min a b) (Nat.max a b+1-Nat.min a b)).length=((b:Int)-(a:Int)).natAbs+1 := by
  rw [len c,intSub,absDiff]
  change ((if a≤b then b else a)+1)-(if a≤b then a else b)=_
  by_cases h:a≤b
  · rw [if_pos h,if_pos h,if_pos h]
    have e:=addSub h
    exact (congrArg (fun t=>t+1-a) e.symm).trans ((congrArg (fun t=>t-a) (Nat.add_assoc _ _ _)).trans (undo a ((b-a)+1)))
  · rw [if_neg h,if_neg h,if_neg h]
    have e:=addSub (Nat.le_of_lt (Nat.lt_of_not_ge h))
    exact (congrArg (fun t=>t+1-b) e.symm).trans ((congrArg (fun t=>t-b) (Nat.add_assoc _ _ _)).trans (undo b ((a-b)+1)))
end Peanlib.NatIntervalExact
#print axioms Peanlib.NatIntervalExact.len
#print axioms Peanlib.NatIntervalExact.unorderedCard