namespace Peanlib.StreamTake
open Stream' Peanlib.ScopeListSum Peanlib.SeqPrefix
universe u v
abbrev Cert := type_of% Replay.exportedNegative
theorem pc (c:Cert) : Peanlib.SeqPrefix.Cert := fun h=>c (fun a _=>a h)
theorem ac (c:Cert) : Peanlib.FunctionIterate.C := fun h=>c (fun _ b=>b h)
theorem takeReadPA (c:Cert) {α:Type u} (s:Stream' α) (n i:Nat) : (s.take n).rotGetOpt i=(if i<n then some (s.get i) else none) := by
  induction n generalizing s i with
  | zero=>change (none:Option α)=if i<0 then some (s.get i) else none;rw [if_neg (Nat.not_lt_zero i)]
  | succ n ih=>
    cases i with
    | zero=>change some (s.get 0)=if 0<n+1 then some (s.get 0) else none;rw [if_pos ((nLtIff _ _).mp (sZero (pc c) n))]
    | succ i=>
      change (s.tail.take n).rotGetOpt i=(if i+1<n+1 then some (s.get (i+1)) else none)
      rw [ih]
      change (if i<n then some (s.get (i+1)) else none)=(if i+1<n+1 then some (s.get (i+1)) else none)
      by_cases h:i<n
      · rw [if_pos h,if_pos ((nLtIff _ _).mp (sShift (pc c) n i ((nLtIff _ _).mpr h)))]
      · rw [if_neg h,if_neg (fun g=>h ((nLtIff _ _).mp (sUnshift (pc c) n i ((nLtIff _ _).mpr g))))]
theorem readSomePA (c:Cert) {α:Type u} (s:Stream' α) {n i:Nat} (h:i<n) : (s.take n).rotGetOpt i=some (s.get i) :=
  (takeReadPA c s n i).trans (if_pos h)
theorem lengthTakePA (c:Cert) {α:Type u} (s:Stream' α) (n:Nat) : (s.take n).length=n := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    change (s.tail.take n).length+1=n+1
    exact Nat.le_antisymm ((nLeIff _ _).mp (sLEShift (pc c) _ _ ((nLeIff _ _).mpr (Nat.le_of_eq (ih s.tail)))))
      ((nLeIff _ _).mp (sLEShift (pc c) _ _ ((nLeIff _ _).mpr (Nat.le_of_eq (ih s.tail).symm))))
theorem getTakePA (c:Cert) {α:Type u} (s:Stream' α) {n i:Nat} (h:i<(s.take n).length) : (s.take n).get ⟨i,h⟩=s.get i := by
  apply Option.some.inj
  exact (rotGetSome (s.take n) i h).symm.trans (readSomePA c s (lengthTakePA c s n ▸ h))
theorem appendReadLeftPA (c:Cert) {α:Type u} (l:List α) (s:Stream' α) (i:Nat) (h:i<l.length) :
    (appendStream' l s).get i=l.get ⟨i,h⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i ((nLtIff _ _).mp (sUnshift (pc c) l.length i ((nLtIff _ _).mpr h)))
theorem succAddPA (c:Cert) (m n:Nat) : (m+1)+n=(m+n)+1 :=
  (Peanlib.FunctionIterate.addComm (ac c) (m+1) n).trans ((Peanlib.FunctionIterate.addSucc (ac c) n m).trans (congrArg (fun k=>k+1) (Peanlib.FunctionIterate.addComm (ac c) n m)))
theorem appendReadRightPA (c:Cert) {α:Type u} (l:List α) (s:Stream' α) (i:Nat) :
    (appendStream' l s).get (l.length+i)=s.get i := by
  induction l with
  | nil=>change s.get (0+i)=s.get i;rw [show 0+i=i from (Peanlib.FunctionIterate.addComm (ac c) 0 i).trans (Peanlib.FunctionIterate.addZero (ac c) i)]
  | cons a l ih=>change (a::appendStream' l s).get ((l.length+1)+i)=s.get i;rw [succAddPA c];exact ih
theorem appendTakePA (c:Cert) {α:Type u} (l:List α) (s:Stream' α) (n:Nat) :
    l++s.take n=(appendStream' l s).take (l.length+n) := by
  induction l with
  | nil=>change s.take n=s.take (0+n);rw [Peanlib.FunctionIterate.addComm (ac c) 0 n,Peanlib.FunctionIterate.addZero (ac c) n]
  | cons a l ih=>
    change a::(l++s.take n)=(a::appendStream' l s).take ((l.length+1)+n)
    rw [succAddPA c]
    exact congrArg (List.cons a) ih
theorem takeAddPA (c:Cert) {α:Type u} (s:Stream' α) (m n:Nat) :
    s.take (m+n)=s.take m++(s.drop m).take n := by
  induction m generalizing s with
  | zero=>rw [Peanlib.FunctionIterate.addComm (ac c) 0 n,Peanlib.FunctionIterate.addZero (ac c) n];rfl
  | succ m ih=>
    rw [succAddPA c]
    change s.head::s.tail.take (m+n)=s.head::(s.tail.take m++(s.drop (m+1)).take n)
    exact congrArg (List.cons s.head) (ih s.tail)
theorem takeSuccPA (c:Cert) {α:Type u} (s:Stream' α) (n:Nat) : s.take (n+1)=s.take n++[s.get n] := by
  have e:=takeAddPA c s n 1
  change s.take (n+1)=s.take n++[s.get (0+n)] at e
  rw [Peanlib.FunctionIterate.addComm (ac c) 0 n,Peanlib.FunctionIterate.addZero (ac c) n] at e
  exact e
theorem dropLastConcatCF {α:Type u} (l:List α) (a:α) : (l++[a]).dropLast=l := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    cases l with
    | nil=>rfl
    | cons x l=>exact congrArg (List.cons b) ih
theorem takeDropLastPA (c:Cert) {α:Type u} (s:Stream' α) (n:Nat) : (s.take n).dropLast=s.take (n-1) := by
  cases n with
  | zero=>rfl
  | succ n=>rw [takeSuccPA c];exact dropLastConcatCF _ _
end Peanlib.StreamTake
