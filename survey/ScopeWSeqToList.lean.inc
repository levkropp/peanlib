namespace Peanlib.WSeqToList
open Stream' Stream'.WSeq Peanlib.ComputationBindCore Peanlib.SeqPrefix Peanlib.ScopeListSum
universe u
abbrev Cert := Peanlib.SeqPrefix.Cert
theorem strictCert (c:Cert) : SortStrict := by
  intro i j h ne bad
  apply c
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro law _
  exact law i j h ne bad
def mapSeqCF {α:Type u} {β:Type u} (f:α→β) (s:Seq α) : Seq β :=
  ⟨fun n=>Option.map f (s.get? n),by
    intro n h
    change Option.map f (s.get? n)=none at h
    have hn:s.get? n=none:=by
      cases e:s.get? n with
      | none=>rfl
      | some x=>rw [e] at h;nomatch h
    change Option.map f (s.get? (n+1))=none
    have he:s.get? (n+1)=none:=s.property hn
    rw [he]
    rfl⟩
def weakOfListCF (c:Cert) {α:Type u} (l:List α) : WSeq α := mapSeqCF some (seqOfListCF c l)
def toListStepCF {α:Type u} (p:List α×WSeq α) : List α⊕(List α×WSeq α) :=
  match Seq.destruct p.2 with
  | none=>Sum.inl p.1.reverse
  | some (none,s')=>Sum.inr (p.1,s')
  | some (some a,s')=>Sum.inr (a::p.1,s')
def toListCF {α:Type u} (s:WSeq α) : Computation (List α) := corecCF toListStepCF ([],s)
theorem appendNilCF {α:Type u} (l:List α) : l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem appendAssocCF {α:Type u} (l r t:List α) : (l++r)++t=l++(r++t) := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem weakNilCF (c:Cert) {α:Type u} : Seq.destruct (weakOfListCF c ([]:List α))=none := rfl
theorem weakConsCF (c:Cert) {α:Type u} (a:α) (l:List α) : Seq.destruct (weakOfListCF c (a::l))=some (some a,weakOfListCF c l) := rfl
theorem toListReadPA (c:Cert) {α:Type u} (acc l:List α) :
    trace toListStepCF (Sum.inr (acc,weakOfListCF c l)) l.length=some (acc.reverse++l) := by
  induction l generalizing acc with
  | nil=>
    change emit toListStepCF (Sum.inr (acc,weakOfListCF c ([]:List α)))=some (acc.reverse++[])
    simp only [emit,Computation.Corec.f,toListStepCF,weakNilCF,-eq_self]
    exact congrArg some (appendNilCF acc.reverse).symm
  | cons a l ih=>
    change trace toListStepCF (Sum.inr (acc,weakOfListCF c (a::l))) (l.length+1)=some (acc.reverse++a::l)
    rw [traceShiftCF]
    have e:advance toListStepCF (Sum.inr (acc,weakOfListCF c (a::l)))=Sum.inr (a::acc,weakOfListCF c l):=by
      simp only [advance,Computation.Corec.f,toListStepCF,weakConsCF,-eq_self] <;> rfl
    rw [e,ih,basicReverseConsPA (sShift c) (sZero c) (strictCert c),appendAssocCF]
    rfl
theorem toListOfListPA (c:Cert) {α:Type u} (l:List α) : l∈toListCF (weakOfListCF c l) :=
  ⟨l.length,(toListReadPA c [] l).symm⟩
end Peanlib.WSeqToList
