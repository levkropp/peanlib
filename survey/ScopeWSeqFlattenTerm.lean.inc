namespace Peanlib.WSeqFlattenTerm
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqHeadFinite Peanlib.ComputationLength Peanlib.ComputationMapFinite Peanlib.ComputationBindCore Peanlib.SeqFinite Peanlib.ScopeListSum
universe u v
abbrev Cert := type_of% Replay.exportedNegative
def seqTraceCF {α:Type u} {β:Type v} (f:β→Option (α×β)) (o:Option β) (n:Nat) : Option α :=
  seqEmit f (Stream'.iterate (seqAdvance f) o n)
theorem seqTraceShiftCF {α:Type u} {β:Type v} (f:β→Option (α×β)) (o:Option β) (n:Nat) :
    seqTraceCF f o (n+1)=seqTraceCF f (seqAdvance f o) n :=
  congrArg (seqEmit f) (iterShiftCF (seqAdvance f) o n)
theorem flattenReadWaitCF {α:Type u} (d:Computation (WSeq α)) (n:Nat) (h:d.val n=none) :
    Seq.get? (flattenCF d) n=some none := by
  induction n generalizing d with
  | zero=>
    change seqEmit flattenStep (some d)=some none
    simp only [seqEmit,Seq.Corec.f,flattenStep,Computation.destruct,h,-eq_self] <;> rfl
  | succ n ih=>
    cases e:d.val 0 with
    | none=>
      change seqTraceCF flattenStep (some d) (n+1)=some none
      rw [seqTraceShiftCF]
      have he:seqAdvance flattenStep (some d)=some d.tail:=by
        simp only [seqAdvance,Seq.Corec.f,flattenStep,Computation.destruct,e,-eq_self] <;> rfl
      rw [he]
      exact ih d.tail h
    | some w=>
      have he:=stableCF d (Nat.zero_le (n+1)) e
      exact False.elim (Option.some_ne_none _ (he.symm.trans h))
theorem destructWaitZeroCF {α:Type u} (s:WSeq α) (h:Seq.get? s 0=some none) : (destructCF s).val 0=none := by
  change emit destructStep (Sum.inr s)=none
  simp only [emit,Computation.Corec.f,destructStep,Seq.destruct,h,-eq_self] <;> rfl
theorem observedNonWaitPA (c:Cert) {α:Type u} (s:WSeq α) (n:Nat) (hm:marked (destructCF s) n) :
    ∃ k,k≤n∧Seq.get? s k≠some none := by
  induction n generalizing s with
  | zero=>
    refine ⟨0,Nat.le_refl 0,?_⟩
    intro h
    change ((destructCF s).val 0).isSome=true at hm
    rw [destructWaitZeroCF s h] at hm
    nomatch hm
  | succ n ih=>
    cases e:Seq.get? s 0 with
    | none=>exact ⟨0,Nat.zero_le _,fun h=>by rw [e] at h;nomatch h⟩
    | some o=>
      cases o with
      | none=>
        change ((destructCF s).val (n+1)).isSome=true at hm
        rw [destructThinkStepCF s e] at hm
        obtain ⟨k,hk,he⟩:=ih (Seq.tail s) hm
        exact ⟨k+1,(nLeIff _ _).mp (Peanlib.SeqPrefix.sLEShift (prefixCert c) _ _ ((nLeIff _ _).mpr hk)),he⟩
      | some a=>exact ⟨0,Nat.zero_le _,fun h=>by rw [e] at h;nomatch h⟩
theorem flattenTermPA (c:Cert) {α:Type u} (d:Computation (WSeq α)) (h:Computation.Terminates (destructCF (flattenCF d))) : Computation.Terminates d := by
  obtain ⟨k,hk,he⟩:=observedNonWaitPA c (flattenCF d) _ (markerSpecPA (findCert c) _ h)
  cases e:d.val k with
  | none=>exact False.elim (he (flattenReadWaitCF d k e))
  | some s=>exact ⟨⟨s,k,e.symm⟩⟩
theorem headTailTermPA (c:Cert) {α:Type u} (s:WSeq α) (h:Computation.Terminates (headCF (tailCF s))) : Computation.Terminates (headCF s) := by
  have hd:Computation.Terminates (destructCF (tailCF s)):=(headTermIffPA c _).mp h
  let f:Option (α×WSeq α)→WSeq α:=fun o=>Option.recOn o WSeq.nil Prod.snd
  let d:Computation (WSeq α):=Computation.map f (destructCF s)
  have hd':Computation.Terminates (destructCF (flattenCF d)):=hd
  have hf:Computation.Terminates d:=flattenTermPA c d hd'
  have hs:Computation.Terminates (destructCF s):=(mapTermIffPA (findCert c) f _).mp hf
  exact (headTermIffPA c s).mpr hs
theorem getTermLePA (c:Cert) {α:Type u} {s:WSeq α} {m n:Nat} (h:m≤n) (ht:Computation.Terminates (Peanlib.WSeqClean.getCF s n)) :
    Computation.Terminates (Peanlib.WSeqClean.getCF s m) := by
  induction h with
  | refl=>exact ht
  | step _ ih=>exact ih (headTailTermPA c _ ht)
theorem headTermOfGetPA (c:Cert) {α:Type u} {s:WSeq α} {n:Nat} (h:Computation.Terminates (Peanlib.WSeqClean.getCF s n)) : Computation.Terminates (headCF s) :=
  getTermLePA c (Nat.zero_le n) h
theorem destructTermOfGetPA (c:Cert) {α:Type u} {s:WSeq α} {n:Nat} (h:Computation.Terminates (Peanlib.WSeqClean.getCF s n)) : Computation.Terminates (destructCF s) :=
  (headTermIffPA c s).mp (headTermOfGetPA c h)
end Peanlib.WSeqFlattenTerm
