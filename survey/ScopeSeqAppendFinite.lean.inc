namespace Peanlib.SeqAppendFinite
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqMembership Peanlib.WSeqFlattenTerm Peanlib.SeqFinite Peanlib.SeqPrefix Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative
def appendStep {α:Type u} (p:Stream'.Seq α×Stream'.Seq α) : Option (α×(Stream'.Seq α×Stream'.Seq α)) :=
  match Seq.destruct p.1 with
  | none=>Seq.omap (fun t=>(Seq.nil,t)) (Seq.destruct p.2)
  | some (a,t)=>some (a,t,p.2)
def appendCF {α:Type u} (s t:Stream'.Seq α) : Stream'.Seq α := seqCorecCF appendStep (s,t)
theorem appendLeftStepCF (s t:Stream'.Seq α) (b:α) (h:Seq.get? s 0=some b) (n:Nat) :
    Seq.get? (appendCF s t) (n+1)=Seq.get? (appendCF (Seq.tail s) t) n := by
  change seqTraceCF appendStep (some (s,t)) (n+1)=seqTraceCF appendStep (some (Seq.tail s,t)) n
  rw [seqTraceShiftCF]
  have e:seqAdvance appendStep (some (s,t))=some (Seq.tail s,t):=by
    simp only [seqAdvance,Seq.Corec.f,appendStep,Seq.destruct,h,-eq_self] <;> rfl
  rw [e]
theorem appendStepNoneCF (s t:Stream'.Seq α) (h:Seq.get? s 0=none) (e:Seq.get? t 0=none) : appendStep (s,t)=none := by
  unfold appendStep
  rw [Peanlib.SeqPrefix.destructNoneCF s h,Peanlib.SeqPrefix.destructNoneCF t e]
  rfl
theorem appendStepRightCF (s t:Stream'.Seq α) (a:α) (h:Seq.get? s 0=none) (e:Seq.get? t 0=some a) :
    appendStep (s,t)=some (a,Seq.nil,Seq.tail t) := by
  unfold appendStep
  rw [Peanlib.SeqPrefix.destructNoneCF s h,Peanlib.SeqPrefix.destructSomeCF t a e]
  rfl
theorem appendNilReadPA (c:Cert) (s t:Stream'.Seq α) (h:Seq.get? s 0=none) (n:Nat) :
    Seq.get? (appendCF s t) n=Seq.get? t n := by
  induction n generalizing s t with
  | zero=>
    change seqEmit appendStep (some (s,t))=Seq.get? t 0
    cases e:Seq.get? t 0 with
    | none=>
      simp only [seqEmit,Seq.Corec.f,appendStepNoneCF s t h e,-eq_self] <;> rfl
    | some a=>
      simp only [seqEmit,Seq.Corec.f,appendStepRightCF s t a h e,-eq_self] <;> rfl
  | succ n ih=>
    change seqTraceCF appendStep (some (s,t)) (n+1)=Seq.get? t (n+1)
    rw [seqTraceShiftCF]
    cases e:Seq.get? t 0 with
    | none=>
      have he:seqAdvance appendStep (some (s,t))=none:=by
        simp only [seqAdvance,Seq.Corec.f,appendStepNoneCF s t h e,-eq_self] <;> rfl
      rw [he,seqTraceNoneCF]
      exact (noneStablePA (prefixCert c) t 0 (n+1) (Nat.zero_le _) e).symm
    | some a=>
      have he:seqAdvance appendStep (some (s,t))=some (Seq.nil,Seq.tail t):=by
        simp only [seqAdvance,Seq.Corec.f,appendStepRightCF s t a h e,-eq_self] <;> rfl
      rw [he]
      exact ih Seq.nil (Seq.tail t) rfl
theorem appendLeftReadPA (c:Cert) (s t:Stream'.Seq α) (n:Nat) (a:α) (h:Seq.get? s n=some a) :
    Seq.get? (appendCF s t) n=some a := by
  induction n generalizing s with
  | zero=>
    change seqEmit appendStep (some (s,t))=some a
    simp only [seqEmit,Seq.Corec.f,appendStep,Seq.destruct,h,-eq_self] <;> rfl
  | succ n ih=>
    obtain ⟨b,e⟩:=someStablePA (prefixCert c) s 0 (n+1) (Nat.zero_le _) a h
    rw [appendLeftStepCF s t b e]
    exact ih (Seq.tail s) h
theorem appendOriginPA (c:Cert) (s t:Stream'.Seq α) (n:Nat) (a:α) (h:Seq.get? (appendCF s t) n=some a) :
    a∈s ∨ a∈t := by
  induction n generalizing s with
  | zero=>
    cases e:Seq.get? s 0 with
    | none=>exact Or.inr ⟨0,(appendNilReadPA c s t e 0).symm.trans h |>.symm⟩
    | some b=>
      have he:=appendLeftReadPA c s t 0 b e
      exact Or.inl ⟨0,h.symm.trans he |>.trans e.symm⟩
  | succ n ih=>
    cases e:Seq.get? s 0 with
    | none=>exact Or.inr ⟨n+1,((appendNilReadPA c s t e (n+1)).symm.trans h).symm⟩
    | some b=>
      rw [appendLeftStepCF s t b e] at h
      cases ih (Seq.tail s) h with
      | inl hm=>exact Or.inl ((show a∈s from by obtain ⟨i,hi⟩:=hm;exact ⟨i+1,hi⟩))
      | inr hm=>exact Or.inr hm
theorem memAppendLeftPA (c:Cert) (s t:Stream'.Seq α) (a:α) (h:a∈s) : a∈appendCF s t := by
  obtain ⟨n,e⟩:=h
  exact ⟨n,(appendLeftReadPA c s t n a e.symm).symm⟩
end Peanlib.SeqAppendFinite
