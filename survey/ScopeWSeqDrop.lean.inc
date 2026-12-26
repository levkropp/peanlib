namespace Peanlib.WSeqDrop
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.FunctionIterate
universe u
theorem dropAddPA (c:C) {α:Type u} (s:WSeq α) (m n:Nat) : dropCF s (m+n)=dropCF (dropCF s m) n := by
  induction n with
  | zero=>rw [addZero c];rfl
  | succ n ih=>rw [addSucc c];exact congrArg tailCF ih
theorem dropTailPA (c:C) {α:Type u} (s:WSeq α) (n:Nat) : dropCF (tailCF s) n=dropCF s (n+1) :=
  (dropAddPA c s 1 n).symm.trans (congrArg (dropCF s) (addComm c 1 n))
theorem getAddPA (c:C) {α:Type u} (s:WSeq α) (m n:Nat) : getCF s (m+n)=getCF (dropCF s m) n :=
  congrArg headCF (dropAddPA c s m n)
theorem getTailPA (c:C) {α:Type u} (s:WSeq α) (n:Nat) : getCF (tailCF s) n=getCF s (n+1) :=
  congrArg headCF (dropTailPA c s n)
end Peanlib.WSeqDrop
