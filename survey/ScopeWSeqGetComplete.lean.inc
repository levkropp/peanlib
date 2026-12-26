namespace Peanlib.WSeqGetComplete
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqHeadFinite Peanlib.WSeqMembership Peanlib.SeqFinite Peanlib.ComputationMapFinite Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative
theorem flattenReadEqPA (c:Cert) (d e:Computation (WSeq α)) (h:∀ i,d.val i=e.val i) (n:Nat) :
    Seq.get? (flattenCF d) n=Seq.get? (flattenCF e) n := by
  induction n generalizing d e with
  | zero=>
    cases hi:d.val 0 with
    | none=>exact (Peanlib.WSeqFlattenTerm.flattenReadWaitCF d 0 hi).trans (Peanlib.WSeqFlattenTerm.flattenReadWaitCF e 0 ((h 0).symm.trans hi)).symm
    | some s=>exact (flattenResultReadPA c d s hi 0).trans (flattenResultReadPA c e s ((h 0).symm.trans hi) 0).symm
  | succ n ih=>
    cases hi:d.val 0 with
    | none=>
      rw [flattenWaitStepCF d hi,flattenWaitStepCF e ((h 0).symm.trans hi)]
      exact ih d.tail e.tail (fun i=>h (i+1))
    | some s=>exact (flattenResultReadPA c d s hi (n+1)).trans (flattenResultReadPA c e s ((h 0).symm.trans hi) (n+1)).symm
theorem tailReadWaitPA (c:Cert) (s:WSeq α) (h:Seq.get? s 0=some none) (n:Nat) :
    Seq.get? (tailCF s) (n+1)=Seq.get? (tailCF (Seq.tail s)) n := by
  let f:Option (α×WSeq α)→WSeq α:=fun o=>Option.recOn o WSeq.nil Prod.snd
  let d:=Computation.map f (destructCF s)
  let e:=Computation.map f (destructCF (Seq.tail s))
  have h0:d.val 0=none:=by
    change (Computation.map f (destructCF s)).val 0=none
    rw [mapReadCF,Peanlib.WSeqFlattenTerm.destructWaitZeroCF s h];rfl
  have he:∀ i,d.tail.val i=e.val i:=by
    intro i
    change d.val (i+1)=e.val i
    exact (mapReadCF f _ _).trans ((congrArg (Option.map f) (destructThinkStepCF s h i)).trans (mapReadCF f _ _).symm)
  exact (flattenWaitStepCF d h0 n).trans (flattenReadEqPA c d.tail e he n)
theorem tailReadHeadPA (c:Cert) (s:WSeq α) (b:α) (h:Seq.get? s 0=some (some b)) (n:Nat) :
    Seq.get? (tailCF s) n=Seq.get? s (n+1) := by
  let f:Option (α×WSeq α)→WSeq α:=fun o=>Option.recOn o WSeq.nil Prod.snd
  let d:=Computation.map f (destructCF s)
  have e:d.val 0=some (Seq.tail s):=by
    change (Computation.map f (destructCF s)).val 0=some (Seq.tail s)
    rw [mapReadCF,destructHeadSomeCF s b h];rfl
  exact flattenResultReadPA c d (Seq.tail s) e n
theorem headMemWaitPA (c:Cert) (s:WSeq α) (h:Seq.get? s 0=some none) (a:α)
    (hm:some a∈headCF (Seq.tail s)) : some a∈headCF s := by
  let f:Option (α×WSeq α)→Option α:=fun o=>Option.map Prod.fst o
  obtain ⟨n,e⟩:=hm
  refine ⟨n+1,?_⟩
  change some (some a)=(Computation.map f (destructCF s)).val (n+1)
  exact e.trans ((mapReadCF f _ _).trans ((congrArg (Option.map f) (destructThinkStepCF s h n)).trans (mapReadCF f _ _).symm)).symm
theorem headOrTailPA (c:Cert) (s:WSeq α) (n:Nat) (a:α) (h:Seq.get? s n=some (some a)) :
    some a∈headCF s ∨ ∃ k,k<n∧Seq.get? (tailCF s) k=some (some a) := by
  induction n generalizing s with
  | zero=>
    have e:some (a,Seq.tail s)∈destructCF s:=⟨0,(destructHeadSomeCF s a h).symm⟩
    exact Or.inl (memMapPA (findCert c) (fun o=>Option.map Prod.fst o) e)
  | succ n ih=>
    cases e:Seq.get? s 0 with
    | none=>
      have ee:=Peanlib.SeqPrefix.noneStablePA (prefixCert c) s 0 (n+1) (Nat.zero_le _) e
      have impossible:=ee.symm.trans h
      nomatch impossible
    | some o=>
      cases o with
      | none=>
        cases ih (Seq.tail s) h with
        | inl hm=>exact Or.inl (headMemWaitPA c s e a hm)
        | inr hm=>
          obtain ⟨k,hk,hr⟩:=hm
          refine Or.inr ⟨k+1,?_ ,(tailReadWaitPA c s e k).trans hr⟩
          exact (nLeIff _ _).mp (Peanlib.SeqPrefix.sLEShift (prefixCert c) _ _ ((nLeIff _ _).mpr hk))
      | some b=>exact Or.inr ⟨n,Nat.le_refl _,(tailReadHeadPA c s b e n).trans h⟩
theorem dropTailCF (s:WSeq α) (n:Nat) : dropCF (tailCF s) n=dropCF s (n+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg tailCF ih
theorem getCompletePA (c:Cert) (s:WSeq α) (n:Nat) (a:α) (h:Seq.get? s n=some (some a)) :
    ∃ k,some a∈Peanlib.WSeqClean.getCF s k := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih=>
    cases headOrTailPA c s n a h with
    | inl hm=>exact ⟨0,hm⟩
    | inr hm=>
      obtain ⟨k,hk,hr⟩:=hm
      obtain ⟨j,hj⟩:=ih k hk (tailCF s) hr
      refine ⟨j+1,?_⟩
      change some a∈headCF (dropCF s (j+1))
      rw [←dropTailCF s j]
      exact hj
theorem getOfMemPA (c:Cert) {s:WSeq α} {a:α} (h:a∈s) : ∃ k,some a∈Peanlib.WSeqClean.getCF s k := by
  obtain ⟨n,e⟩:=h
  exact getCompletePA c s n a e.symm
end Peanlib.WSeqGetComplete
