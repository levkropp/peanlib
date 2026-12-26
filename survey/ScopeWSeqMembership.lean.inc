namespace Peanlib.WSeqMembership
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqHeadFinite Peanlib.WSeqFlattenTerm Peanlib.ComputationLength Peanlib.ComputationMapFinite Peanlib.ComputationBindCore Peanlib.SeqFinite Peanlib.ScopeListSum
universe u v
abbrev Cert := type_of% Replay.exportedNegative
theorem seqTraceNoneCF {α:Type u} {β:Type v} (f:β→Option (α×β)) (n:Nat) : seqTraceCF f none n=none := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (seqTraceShiftCF f none n).trans ih
theorem flattenWaitStepCF {α:Type u} (d:Computation (WSeq α)) (e:d.val 0=none) (n:Nat) :
    Seq.get? (flattenCF d) (n+1)=Seq.get? (flattenCF d.tail) n := by
  change seqTraceCF flattenStep (some d) (n+1)=seqTraceCF flattenStep (some d.tail) n
  rw [seqTraceShiftCF]
  have he:seqAdvance flattenStep (some d)=some d.tail:=by
    simp only [seqAdvance,Seq.Corec.f,flattenStep,Computation.destruct,e,-eq_self] <;> rfl
  rw [he]
theorem flattenResultReadPA (c:Cert) {α:Type u} (d:Computation (WSeq α)) (s:WSeq α) (e:d.val 0=some s) (n:Nat) :
    Seq.get? (flattenCF d) n=Seq.get? s n := by
  induction n generalizing d s with
  | zero=>
    change seqEmit flattenStep (some d)=Seq.get? s 0
    cases h:Seq.get? s 0 <;> simp only [seqEmit,Seq.Corec.f,flattenStep,Computation.destruct,e,Seq.destruct,Seq.omap,h,-eq_self] <;> rfl
  | succ n ih=>
    change seqTraceCF flattenStep (some d) (n+1)=Seq.get? s (n+1)
    rw [seqTraceShiftCF]
    cases h:Seq.get? s 0 with
    | none=>
      have he:seqAdvance flattenStep (some d)=none:=by
        simp only [seqAdvance,Seq.Corec.f,flattenStep,Computation.destruct,e,Seq.destruct,Seq.omap,h,-eq_self] <;> rfl
      rw [he,seqTraceNoneCF]
      exact (Peanlib.SeqPrefix.noneStablePA (prefixCert c) s 0 (n+1) (Nat.zero_le _) h).symm
    | some a=>
      have he:seqAdvance flattenStep (some d)=some (Computation.pure (Seq.tail s)):=by
        simp only [seqAdvance,Seq.Corec.f,flattenStep,Computation.destruct,e,Seq.destruct,Seq.omap,h,-eq_self] <;> rfl
      rw [he]
      exact ih (Computation.pure (Seq.tail s)) (Seq.tail s) rfl
theorem flattenMemOriginPA (c:Cert) {α:Type u} (d:Computation (WSeq α)) (n:Nat) (a:α)
    (h:Seq.get? (flattenCF d) n=some (some a)) : ∃ s,s∈d∧a∈s := by
  induction n generalizing d with
  | zero=>
    cases e:d.val 0 with
    | none=>have he:=flattenReadWaitCF d 0 e;rw [he] at h;nomatch h
    | some s=>exact ⟨s,⟨0,e.symm⟩,⟨0,( (flattenResultReadPA c d s e 0).symm.trans h).symm⟩⟩
  | succ n ih=>
    cases e:d.val 0 with
    | none=>
      rw [flattenWaitStepCF d e] at h
      obtain ⟨s,⟨k,hk⟩,ha⟩:=ih d.tail h
      exact ⟨s,⟨k+1,hk⟩,ha⟩
    | some s=>exact ⟨s,⟨0,e.symm⟩,⟨n+1,((flattenResultReadPA c d s e _).symm.trans h).symm⟩⟩
theorem memTailLiftCF {α:Type u} (s:WSeq α) {a:α} (h:WSeq.Mem (Seq.tail s) a) : a∈s := by
  obtain ⟨k,e⟩:=h
  exact ⟨k+1,e⟩
theorem destructResultAtPA (c:Cert) {α:Type u} (s:WSeq α) (n:Nat) (a:α) (t:WSeq α)
    (h:(destructCF s).val n=some (some (a,t))) : a∈s∧∀ b∈t,b∈s := by
  induction n generalizing s with
  | zero=>
    cases e:Seq.get? s 0 with
    | none=>rw [destructHeadNilCF s e] at h;nomatch h
    | some o=>
      cases o with
      | none=>rw [destructWaitZeroCF s e] at h;nomatch h
      | some b=>
        have eq:=Option.some.inj (Option.some.inj ((destructHeadSomeCF s b e).symm.trans h))
        have eb:=congrArg Prod.fst eq
        have et:(Seq.tail s : WSeq α)=t:=congrArg Prod.snd eq
        exact ⟨⟨0,(congrArg (fun x=>some (some x)) eb).symm.trans e.symm⟩,fun x hx=>memTailLiftCF s (et.symm ▸ hx)⟩
  | succ n ih=>
    cases e:Seq.get? s 0 with
    | none=>
      have he:=stableCF (destructCF s) (Nat.zero_le (n+1)) (destructHeadNilCF s e)
      have eq:=he.symm.trans h
      nomatch eq
    | some o=>
      cases o with
      | none=>
        rw [destructThinkStepCF s e] at h
        obtain ⟨ha,ht⟩:=ih (Seq.tail s) h
        exact ⟨memTailLiftCF s ha,fun x hx=>memTailLiftCF s (ht x hx)⟩
      | some b=>
        have he:=stableCF (destructCF s) (Nat.zero_le (n+1)) (destructHeadSomeCF s b e)
        have eq:=Option.some.inj (Option.some.inj (he.symm.trans h))
        have eb:=congrArg Prod.fst eq
        have et:(Seq.tail s : WSeq α)=t:=congrArg Prod.snd eq
        exact ⟨⟨0,(congrArg (fun x=>some (some x)) eb).symm.trans e.symm⟩,fun x hx=>memTailLiftCF s (et.symm ▸ hx)⟩
theorem destructResultMemPA (c:Cert) {α:Type u} (s:WSeq α) (a:α) (t:WSeq α) (h:some (a,t)∈destructCF s) : a∈s∧∀ b∈t,b∈s := by
  let ht:Computation.Terminates (destructCF s):=⟨⟨some (a,t),h⟩⟩
  have e:=getEqPA (findCert c) (destructCF s) ht h
  have r:=getAtPA (findCert c) (destructCF s) ht
  rw [e] at r
  exact destructResultAtPA c s _ a t r.symm
theorem tailMemOriginPA (c:Cert) {α:Type u} (s:WSeq α) (a:α) (h:a∈tailCF s) :
    ∃ b t,some (b,t)∈destructCF s∧a∈t := by
  obtain ⟨n,e⟩:=h
  let f:Option (α×WSeq α)→WSeq α:=fun o=>Option.recOn o WSeq.nil Prod.snd
  let d:Computation (WSeq α):=Computation.map f (destructCF s)
  obtain ⟨w,hw,ha⟩:=flattenMemOriginPA c d n a e.symm
  obtain ⟨o,ho,eo⟩:=memOfMapPA (findCert c) hw
  cases o with
  | none=>
    change (WSeq.nil:WSeq α)=w at eo
    have hnil:a∈(WSeq.nil:WSeq α):=eo.symm ▸ ha
    obtain ⟨i,hi⟩:=hnil
    nomatch hi
  | some p=>
    have he:p.2=w:=eo
    exact ⟨p.1,p.2,ho,he.symm ▸ ha⟩
theorem memOfTailPA (c:Cert) {α:Type u} {s:WSeq α} {a:α} (h:a∈tailCF s) : a∈s := by
  obtain ⟨b,t,hb,ha⟩:=tailMemOriginPA c s a h
  exact (destructResultMemPA c s b t hb).2 a ha
theorem memOfDropPA (c:Cert) {α:Type u} {s:WSeq α} {a:α} {n:Nat} (h:a∈dropCF s n) : a∈s := by
  induction n with
  | zero=>exact h
  | succ n ih=>exact ih (memOfTailPA c h)
theorem getMemPA (c:Cert) {α:Type u} {s:WSeq α} {a:α} {n:Nat}
    (h:some a∈Peanlib.WSeqClean.getCF s n) : a∈s := by
  obtain ⟨o,ho,e⟩:=memOfMapPA (findCert c) h
  cases o with
  | none=>nomatch e
  | some p=>
    obtain ⟨b,t⟩:=p
    have eq:b=a:=Option.some.inj e
    exact memOfDropPA c (eq ▸ (destructResultMemPA c _ b t ho).1)
theorem destructSomeOfTailSomePA (c:Cert) {α:Type u} {s:WSeq α} {a:α×WSeq α} (h:some a∈destructCF (tailCF s)) :
    ∃ a',some a'∈destructCF s := by
  have ha: a.1∈tailCF s:=(destructResultMemPA c _ a.1 a.2 h).1
  obtain ⟨b,t,hb,_⟩:=tailMemOriginPA c s a.1 ha
  exact ⟨(b,t),hb⟩
theorem headSomeOfTailSomePA (c:Cert) {α:Type u} {s:WSeq α} {a:α}
    (h:some a∈headCF (tailCF s)) : ∃ a',some a'∈headCF s := by
  obtain ⟨o,ho,e⟩:=memOfMapPA (findCert c) h
  cases o with
  | none=>nomatch e
  | some p=>
    obtain ⟨p',hp⟩:=destructSomeOfTailSomePA c ho
    exact ⟨p'.1,memMapPA (findCert c) (fun o=>Option.map Prod.fst o) hp⟩
theorem headSomeOfGetSomePA (c:Cert) {α:Type u} {s:WSeq α} {a:α} {n:Nat}
    (h:some a∈Peanlib.WSeqClean.getCF s n) : ∃ a',some a'∈headCF s := by
  induction n generalizing a with
  | zero=>exact ⟨a,h⟩
  | succ n ih=>
    obtain ⟨b,hb⟩:=headSomeOfTailSomePA c h
    exact ih hb
end Peanlib.WSeqMembership
