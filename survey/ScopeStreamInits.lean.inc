namespace Peanlib.StreamInits
open Stream' Peanlib.ScopeListSum Peanlib.StreamTake
universe u
theorem iterShiftCF {α:Type u} (g:α→α) (x:α) (n:Nat) : Stream'.iterate g x (n+1)=Stream'.iterate g (g x) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg g ih
def initsStep {α:Type u} (p:List α×Stream' α) := (p.1++[p.2.head],p.2.tail)
theorem initShiftCF {α:Type u} (l:List α) (s:Stream' α) (n:Nat) :
    (initsCore l s).get (n+1)=(initsCore (l++[s.head]) s.tail).get n :=
  congrArg Prod.fst (iterShiftCF initsStep (l,s) n)
theorem appendAssocCF {α:Type u} (l r t:List α) : (l++r)++t=l++(r++t) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih
theorem appendNilCF {α:Type u} (l:List α) : l++[]=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih
theorem initsReadPA (c:Cert) {α:Type u} (l:List α) (s:Stream' α) (n:Nat) : (initsCore l s).get n=l++s.take n := by
  induction n generalizing l s with
  | zero=>exact (appendNilCF l).symm
  | succ n ih=>
    rw [initShiftCF,ih,appendAssocCF]
    have e:=takeAddPA c s 1 n
    rw [Peanlib.FunctionIterate.addComm (ac c) 1 n] at e
    exact congrArg (fun t=>l++t) e.symm
theorem consInitsReadPA (c:Cert) {α:Type u} (a:α) (n:Nat) (l:List α) (s:Stream' α) :
    a::(initsCore l s).get n=(initsCore (a::l) s).get n := by
  rw [initsReadPA c,initsReadPA c]
  rfl
theorem getInitsPA (c:Cert) {α:Type u} (n:Nat) (s:Stream' α) : s.inits.get n=s.take (n+1) := by
  change (initsCore [s.head] s.tail).get n=s.take (n+1)
  rw [initsReadPA c]
  rfl
theorem memAppendRightPA (c:Cert) {α:Type u} {a:α} (l:List α) {s:Stream' α} (h:a∈s) : a∈appendStream' l s := by
  obtain ⟨n,e⟩:=h
  exact ⟨l.length+n,e.trans (appendReadRightPA c l s n).symm⟩
theorem memAppendLeftPA (c:Cert) {α:Type u} {a:α} {l:List α} (s:Stream' α) (h:a∈l) : a∈appendStream' l s := by
  obtain ⟨i,e⟩:=basicMemGetPA (Peanlib.SeqPrefix.sShift (pc c)) (Peanlib.SeqPrefix.sZero (pc c)) h
  exact ⟨i.val,e.symm.trans (appendReadLeftPA c l s i.val i.isLt).symm⟩
theorem cyclePrefixReadPA (c:Cert) {α:Type u} (a:α) (l:List α) (z:α) (r:List α) (i:Nat) (h:i<(a::l).length) :
    (Stream'.corec Stream'.cycleF Stream'.cycleG (a,l,z,r)).get i=(a::l).get ⟨i,h⟩ := by
  induction l generalizing a i with
  | nil=>
    cases i with
    | zero=>rfl
    | succ i=>exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp (Peanlib.SeqPrefix.sUnshift (pc c) 0 i ((nLtIff _ _).mpr h))))
  | cons b l ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      change Stream'.cycleF (Stream'.iterate Stream'.cycleG (a,b::l,z,r) (i+1))=(b::l).get ⟨i,((nLtIff _ _).mp (Peanlib.SeqPrefix.sUnshift (pc c) (l.length+1) i ((nLtIff _ _).mpr h)))⟩
      rw [iterShiftCF]
      exact ih b i _
theorem memCyclePA (c:Cert) {α:Type u} {a:α} {l:List α} (h:l≠[]) (ha:a∈l) : a∈cycle l h := by
  obtain ⟨i,e⟩:=basicMemGetPA (Peanlib.SeqPrefix.sShift (pc c)) (Peanlib.SeqPrefix.sZero (pc c)) ha
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons b l=>exact ⟨i.val,e.symm.trans (cyclePrefixReadPA c b l b l i.val i.isLt).symm⟩
end Peanlib.StreamInits
