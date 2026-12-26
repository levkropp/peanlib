namespace Peanlib.SeqDrop
open Stream' Stream'.Seq Peanlib.FunctionIterate
universe u
theorem dropReadPA (c:C) {α:Type u} (s:Seq α) (n m:Nat) : (s.drop n).get? m=s.get? (n+m) := by
  induction n generalizing m with
  | zero=>rw [addComm c 0 m,addZero c];rfl
  | succ n ih=>
    change (s.drop n).get? (m+1)=s.get? (n.succ+m)
    rw [ih]
    have e:n+(m+1)=n.succ+m := (addSucc c n m).trans ((congrArg Nat.succ (addComm c n m)).trans ((addSucc c m n).symm.trans (addComm c m n.succ)))
    rw [e]
theorem dropAddPA (c:C) {α:Type u} (s:Seq α) (m n:Nat) : s.drop (m+n)=(s.drop m).drop n := by
  induction n with
  | zero=>rw [addZero c];rfl
  | succ n ih=>rw [addSucc c];exact congrArg Seq.tail ih
theorem dropTailPA (c:C) {α:Type u} (s:Seq α) (n:Nat) : s.tail.drop n=s.drop (n+1) :=
  (dropAddPA c s 1 n).symm.trans (congrArg (s.drop) (addComm c 1 n))
theorem headDropPA (c:C) {α:Type u} (s:Seq α) (n:Nat) : (s.drop n).head=s.get? n :=
  (dropReadPA c s n 0).trans (congrArg (s.get?) (addZero c n))
theorem dropSuccConsPA (c:C) {α:Type u} (x:α) (s:Seq α) (n:Nat) : (Seq.cons x s).drop (n+1)=s.drop n :=
  (dropTailPA c (Seq.cons x s) n).symm
theorem dropNilPA (c:C) (α:Type u) (n:Nat) : (Seq.nil:Seq α).drop n=Seq.nil := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [←dropTailPA c];exact ih
end Peanlib.SeqDrop
