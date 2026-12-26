namespace Peanlib.StreamInterleave
open Stream' Peanlib.FunctionIterate
universe u
theorem iterShiftCF {α:Type u} (g:α→α) (x:α) (n:Nat) : Stream'.iterate g x (n+1)=Stream'.iterate g (g x) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg g ih
def interStep {α:Type u} (p:Stream' α×Stream' α) := (p.2,p.1.tail)
theorem interShiftCF {α:Type u} (s t:Stream' α) (n:Nat) : (s⋈t).get (n+1)=(t⋈s.tail).get n :=
  congrArg (fun p:Stream' α×Stream' α=>p.1.head) (iterShiftCF interStep (s,t) n)
theorem interLeftPA (c:C) {α:Type u} (n:Nat) (s t:Stream' α) : (s⋈t).get (2*n)=s.get n := by
  induction n generalizing s t with
  | zero=>rfl
  | succ n ih=>
    rw [mulSucc c 2 n]
    exact (interShiftCF s t (2*n+1)).trans ((interShiftCF t s.tail (2*n)).trans (ih s.tail t.tail))
theorem interRightPA (c:C) {α:Type u} (n:Nat) (s t:Stream' α) : (s⋈t).get (2*n+1)=t.get n :=
  (interShiftCF s t (2*n)).trans (interLeftPA c n t s.tail)
theorem evenShiftCF {α:Type u} (s:Stream' α) (n:Nat) : s.even.get (n+1)=s.tail.tail.even.get n :=
  congrArg Stream'.head (iterShiftCF (fun s:Stream' α=>s.tail.tail) s n)
theorem evenReadPA (c:C) {α:Type u} (n:Nat) (s:Stream' α) : s.even.get n=s.get (2*n) := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    rw [mulSucc c 2 n]
    exact (evenShiftCF s n).trans (ih s.tail.tail)
theorem oddReadPA (c:C) {α:Type u} (n:Nat) (s:Stream' α) : s.odd.get n=s.get (2*n+1) := evenReadPA c n s.tail
theorem interMemLeftPA (c:C) {α:Type u} {a:α} (s t:Stream' α) (h:a∈s) : a∈s⋈t := by
  obtain ⟨n,e⟩:=h
  exact ⟨2*n,e.trans (interLeftPA c n s t).symm⟩
theorem interMemRightPA (c:C) {α:Type u} {a:α} (s t:Stream' α) (h:a∈t) : a∈s⋈t := by
  obtain ⟨n,e⟩:=h
  exact ⟨2*n+1,e.trans (interRightPA c n s t).symm⟩
theorem evenMemPA (c:C) {α:Type u} (a:α) (s:Stream' α) (h:a∈s.even) : a∈s := by
  obtain ⟨n,e⟩:=h
  exact ⟨2*n,e.trans (evenReadPA c n s)⟩
theorem oddMemPA (c:C) {α:Type u} (a:α) (s:Stream' α) (h:a∈s.odd) : a∈s := by
  obtain ⟨n,e⟩:=h
  exact ⟨2*n+1,e.trans (oddReadPA c n s)⟩
theorem streamDropReadPA (c:C) {α:Type u} (n m:Nat) (s:Stream' α) : (s.drop m).get n=s.get (m+n) := congrArg s (addComm c n m)
end Peanlib.StreamInterleave
