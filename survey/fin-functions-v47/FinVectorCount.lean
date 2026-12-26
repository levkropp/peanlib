import FinCountClean
import Mathlib.Data.Fintype.Fin
namespace Peanlib.FinVectorCount
open Peanlib.FinCountClean

theorem goCount {α:Type u} (p:α→Bool) (l:List α) (k:Nat) : List.countP.go p l k=List.countP.go p l 0+k := by
  induction l generalizing k with
  | nil=>exact (Nat.zero_add k).symm
  | cons b l ih=>
    change (bif p b then List.countP.go p l (k+1) else List.countP.go p l k)=(bif p b then List.countP.go p l 1 else List.countP.go p l 0)+k
    cases e:p b with
    | false=>exact ih k
    | true=>
      change List.countP.go p l (k+1)=List.countP.go p l 1+k
      rw [ih (k+1),ih 1,Nat.add_assoc,Nat.add_comm k 1,←Nat.add_assoc]

theorem countCons {α:Type u} [DecidableEq α] (a b:α) (l:List α) : (b::l).count a=(if b=a then 1 else 0)+l.count a := by
  change (bif decide (b=a) then List.countP.go (fun x=>x==a) l 1 else List.countP.go (fun x=>x==a) l 0)=_
  by_cases e:b=a
  · rw [decide_eq_true e,if_pos e,goCount]
    exact Nat.add_comm _ _
  · rw [decide_eq_false e,if_neg e]
    exact (Nat.zero_add _).symm
theorem listCount (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) :
    count (fun i:Fin l.length=>l.get i=a)=l.count a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have eq:=succCountPrime c (fun i:Fin (l.length+1)=>(b::l).get i=a)
    change count (fun i:Fin (l.length+1)=>(b::l).get i=a)=(if b=a then 1 else 0)+count (fun i:Fin l.length=>l.get i=a) at eq
    exact eq.trans ((congrArg (Nat.add (if b=a then 1 else 0)) ih).trans (countCons a b l).symm)

theorem vectorCount (c:Cert) {α:Type u} [DecidableEq α] {n:Nat} (a:α) (v:List.Vector α n) :
    count (fun i:Fin n=>v.get i=a)=v.toList.count a := by
  rcases v with ⟨l,h⟩
  subst n
  exact listCount c a l
end Peanlib.FinVectorCount
#print axioms Peanlib.FinVectorCount.goCount
#print axioms Peanlib.FinVectorCount.countCons
#print axioms Peanlib.FinVectorCount.listCount
#print axioms Peanlib.FinVectorCount.vectorCount