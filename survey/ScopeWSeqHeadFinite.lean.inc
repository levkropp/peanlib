namespace Peanlib.WSeqHeadFinite
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.ComputationLength Peanlib.ComputationMapFinite Peanlib.ComputationBindCore Peanlib.SeqFinite Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative
theorem destructHeadNilCF {α:Type u} (s:WSeq α) (h:Seq.get? s 0=none) : (destructCF s).val 0=some none := by
  change emit destructStep (Sum.inr s)=some none
  simp only [emit,Computation.Corec.f,destructStep,Seq.destruct,h,-eq_self] <;> rfl
theorem destructHeadSomeCF {α:Type u} (s:WSeq α) (a:α) (h:Seq.get? s 0=some (some a)) :
    (destructCF s).val 0=some (some (a,Seq.tail s)) := by
  change emit destructStep (Sum.inr s)=some (some (a,Seq.tail s))
  simp only [emit,Computation.Corec.f,destructStep,Seq.destruct,h,-eq_self] <;> rfl
theorem destructThinkStepCF {α:Type u} (s:WSeq α) (h:Seq.get? s 0=some none) (n:Nat) :
    (destructCF s).val (n+1)=(destructCF (Seq.tail s)).val n := by
  change trace destructStep (Sum.inr s) (n+1)=trace destructStep (Sum.inr (Seq.tail s)) n
  rw [traceShiftCF]
  have he:advance destructStep (Sum.inr s)=Sum.inr (Seq.tail s) := by
    simp only [advance,Computation.Corec.f,destructStep,Seq.destruct,h,-eq_self] <;> rfl
  rw [he]
  rfl
theorem observedWithinPA (c:Cert) {α:Type u} (s:WSeq α) (n:Nat) (a:α) (h:Seq.get? s n=some (some a)) :
    ∃ k,k≤n∧marked (destructCF s) k := by
  induction n generalizing s with
  | zero=>
    refine ⟨0,Nat.le_refl 0,?_⟩
    change ((destructCF s).val 0).isSome=true
    rw [destructHeadSomeCF s a h];rfl
  | succ n ih=>
    cases e:Seq.get? s 0 with
    | none=>
      refine ⟨0,Nat.zero_le _,?_⟩
      change ((destructCF s).val 0).isSome=true
      rw [destructHeadNilCF s e];rfl
    | some o=>
      cases o with
      | none=>
        obtain ⟨k,hk,hmark⟩:=ih (Seq.tail s) h
        refine ⟨k+1,(nLeIff _ _).mp (Peanlib.SeqPrefix.sLEShift (prefixCert c) _ _ ((nLeIff _ _).mpr hk)),?_⟩
        change ((destructCF s).val (k+1)).isSome=true
        rw [destructThinkStepCF s e];exact hmark
      | some b=>
        refine ⟨0,Nat.zero_le _,?_⟩
        change ((destructCF s).val 0).isSome=true
        rw [destructHeadSomeCF s b e];rfl
theorem headTermIffPA (c:Cert) {α:Type u} (s:WSeq α) : Computation.Terminates (headCF s)↔Computation.Terminates (destructCF s) :=
  mapTermIffPA (findCert c) (fun o=>Option.map Prod.fst o) (destructCF s)
theorem headTermOfMemPA (c:Cert) {α:Type u} {s:WSeq α} {a:α} (h:a∈s) : Computation.Terminates (headCF s) := by
  obtain ⟨n,e⟩:=h
  obtain ⟨k,hk,hmark⟩:=observedWithinPA c s n a e.symm
  have ht:Computation.Terminates (destructCF s):=⟨⟨((destructCF s).val k).get hmark,k,optionGetCF _ hmark⟩⟩
  exact (headTermIffPA c s).mpr ht
end Peanlib.WSeqHeadFinite
