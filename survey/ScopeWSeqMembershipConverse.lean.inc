namespace Peanlib.WSeqMembershipConverse
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqHeadFinite Peanlib.WSeqMembership Peanlib.ComputationLength Peanlib.SeqFinite
universe u
abbrev Cert := type_of% Replay.exportedNegative
theorem firstOrTailCF (s:WSeq α) (a b:α) (e:Seq.get? s 0=some (some b)) (h:a∈s) :
    a=b ∨ WSeq.Mem (Seq.tail s) a := by
  obtain ⟨i,hi⟩:=h
  cases i with
  | zero=>exact Or.inl (Option.some.inj (Option.some.inj (hi.trans e)))
  | succ i=>exact Or.inr ⟨i,hi⟩
theorem destructResultOfMemAtPA (c:Cert) (s:WSeq α) (n:Nat) (b:α) (t:WSeq α)
    (e:(destructCF s).val n=some (some (b,t))) (a:α) (h:a∈s) : a=b ∨ a∈t := by
  induction n generalizing s with
  | zero=>
    cases h0:Seq.get? s 0 with
    | none=>rw [destructHeadNilCF s h0] at e;nomatch e
    | some o=>
      cases o with
      | none=>rw [Peanlib.WSeqFlattenTerm.destructWaitZeroCF s h0] at e;nomatch e
      | some z=>
        have eq:=Option.some.inj (Option.some.inj ((destructHeadSomeCF s z h0).symm.trans e))
        have ez:=congrArg Prod.fst eq
        have et:(Seq.tail s : WSeq α)=t:=congrArg Prod.snd eq
        cases firstOrTailCF s a z h0 h with
        | inl hh=>exact Or.inl (hh.trans ez)
        | inr hh=>exact Or.inr (et ▸ hh)
  | succ n ih=>
    cases h0:Seq.get? s 0 with
    | none=>
      have he:=stableCF (destructCF s) (Nat.zero_le (n+1)) (destructHeadNilCF s h0)
      have eq:=he.symm.trans e
      nomatch eq
    | some o=>
      cases o with
      | none=>
        rw [destructThinkStepCF s h0] at e
        obtain ⟨i,hi⟩:=h
        cases i with
        | zero=>have eq:=hi.trans h0;nomatch eq
        | succ i=>exact ih (Seq.tail s) e ⟨i,hi⟩
      | some z=>
        have he:=stableCF (destructCF s) (Nat.zero_le (n+1)) (destructHeadSomeCF s z h0)
        have eq:=Option.some.inj (Option.some.inj (he.symm.trans e))
        have ez:=congrArg Prod.fst eq
        have et:(Seq.tail s : WSeq α)=t:=congrArg Prod.snd eq
        cases firstOrTailCF s a z h0 h with
        | inl hh=>exact Or.inl (hh.trans ez)
        | inr hh=>exact Or.inr (et ▸ hh)
theorem eqOrMemPA (c:Cert) {s:WSeq α} {a b:α} {t:WSeq α} (h:some (b,t)∈destructCF s) :
    a∈s ↔ a=b ∨ a∈t := by
  let ht:Computation.Terminates (destructCF s):=⟨⟨some (b,t),h⟩⟩
  have e:=getEqPA (findCert c) (destructCF s) ht h
  have r:=getAtPA (findCert c) (destructCF s) ht
  rw [e] at r
  exact ⟨destructResultOfMemAtPA c s _ b t r.symm a,fun h' => match h' with | .inl eq => eq.symm ▸ (destructResultMemPA c s b t h).1 | .inr hm => (destructResultMemPA c s b t h).2 a hm⟩
theorem memConsIffPA (c:Cert) (s:WSeq α) (b a:α) : a∈WSeq.cons b s ↔ a=b ∨ a∈s := by
  have h:some (b,s)∈destructCF (WSeq.cons b s):=⟨0,(destructHeadSomeCF (WSeq.cons b s) b rfl).symm⟩
  exact eqOrMemPA c h
end Peanlib.WSeqMembershipConverse
