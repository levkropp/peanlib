namespace Peanlib.SeqLength
open Stream' Stream'.Seq Peanlib.FinPredicate Peanlib.NatFindClean Peanlib.NatFindPA
universe u v

def termDecCF {α:Type u} (s:Seq α) (n:Nat) : Decidable (s.TerminatedAt n) :=
  decidable_of_iff' ((s.get? n).isNone=true) (by
    change (s.get? n=none)↔((s.get? n).isNone=true)
    cases s.get? n with
    | none=>exact ⟨fun _=>rfl,fun _=>rfl⟩
    | some a=>exact ⟨fun h=>(nomatch h),fun h=>(nomatch h)⟩)

noncomputable def seqLengthCF {α:Type u} (s:Seq α) (h:s.Terminates) : Nat := @Peanlib.NatFindClean.find s.TerminatedAt (termDecCF s) h

theorem lengthSpecPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) : s.TerminatedAt (seqLengthCF s h) :=
  @Peanlib.NatFindPA.spec c s.TerminatedAt (termDecCF s) h

theorem lengthMinPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) (hn:n<seqLengthCF s h) : ¬s.TerminatedAt n :=
  @Peanlib.NatFindPA.min c s.TerminatedAt (termDecCF s) h n hn

theorem lengthBoundPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) (hn:s.TerminatedAt n) : seqLengthCF s h≤n :=
  @Peanlib.NatFindPA.leOfPos c s.TerminatedAt (termDecCF s) h n hn

theorem lengthEqPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) : seqLengthCF s h=n ↔ s.TerminatedAt n ∧ ∀ m<n,¬s.TerminatedAt m :=
  @Peanlib.NatFindPA.eqIff c s.TerminatedAt (termDecCF s) h n

theorem stableCF {α:Type u} (s:Seq α) {m n:Nat} (h:m≤n) (e:s.TerminatedAt m) : s.TerminatedAt n := by
  induction h with
  | refl=>exact e
  | step _ ih=>exact s.2 ih

theorem nilTermCF (α:Type u) : (Stream'.Seq.nil:Seq α).Terminates := ⟨0,rfl⟩

theorem lengthNilPA (c:Cert) (α:Type u) : seqLengthCF (Stream'.Seq.nil:Seq α) (nilTermCF α)=0 :=
  (@Peanlib.NatFindPA.eqZero c (Stream'.Seq.nil:Seq α).TerminatedAt (termDecCF _) (nilTermCF α)).mpr rfl

theorem consTermCF {α:Type u} (a:α) (s:Seq α) (h:s.Terminates) : (Stream'.Seq.cons a s).Terminates :=
  let ⟨n,e⟩:=h;⟨n+1,e⟩

theorem lengthConsPA (c:Cert) {α:Type u} (a:α) (s:Seq α) (h:s.Terminates) : seqLengthCF (Stream'.Seq.cons a s) (consTermCF a s h)=seqLengthCF s h+1 := by
  apply (lengthEqPA c _ _ _).mpr
  refine ⟨lengthSpecPA c s h,?_⟩
  intro n hn
  cases n with
  | zero=>intro g;nomatch g
  | succ n=>exact lengthMinPA c s h n (Nat.le_of_succ_le_succ hn)

theorem termConsIffPA (c:Cert) {α:Type u} (a:α) (s:Seq α) : (Stream'.Seq.cons a s).Terminates↔s.Terminates := by
  constructor
  · intro h
    have e:=lengthSpecPA c (Stream'.Seq.cons a s) h
    cases q:seqLengthCF (Stream'.Seq.cons a s) h with
    | zero=>rw [q] at e;nomatch e
    | succ n=>rw [q] at e;exact ⟨n,e⟩
  · exact consTermCF a s

theorem leLengthTermPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) : seqLengthCF s h≤n↔s.TerminatedAt n :=
  ⟨fun p=>stableCF s p (lengthSpecPA c s h),lengthBoundPA c s h n⟩

theorem leLengthExistsPA (c:Cert) {α:Type u} (s:Seq α) (n:Nat) : (∃ h:s.Terminates,seqLengthCF s h≤n)↔s.TerminatedAt n :=
  ⟨fun ⟨h,e⟩=>(leLengthTermPA c s h n).mp e,fun t=>⟨⟨n,t⟩,lengthBoundPA c s ⟨n,t⟩ n t⟩⟩

theorem ltLengthPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) : n<seqLengthCF s h↔∃ a:α,s.get? n=some a := by
  constructor
  · intro e
    cases hn:s.get? n with
    | none=>exact False.elim (lengthMinPA c s h n e hn)
    | some a=>exact ⟨a,rfl⟩
  · rintro ⟨a,e⟩
    apply Nat.lt_of_not_ge
    intro hb
    have hn: s.get? n=none:=(leLengthTermPA c s h n).mp hb
    rw [e] at hn;nomatch hn

theorem ltLengthAllPA (c:Cert) {α:Type u} (s:Seq α) (n:Nat) : (∀ h:s.Terminates,n<seqLengthCF s h)↔∃ a:α,s.get? n=some a := by
  constructor
  · intro H
    cases e:s.get? n with
    | none=>have h:s.Terminates:=⟨n,e⟩;exact False.elim (lengthMinPA c s h n (H h) e)
    | some a=>exact ⟨a,rfl⟩
  · intro H h;exact (ltLengthPA c s h n).mpr H

theorem nonTermIffPA (c:Cert) {α:Type u} (s:Seq α) : ¬s.Terminates↔∀ n,(s.get? n).isSome := by
  constructor
  · intro h n;cases e:s.get? n with
    | none=>exact False.elim (h ⟨n,e⟩)
    | some a=>rfl
  · intro h ht
    have g:=h (seqLengthCF s ht)
    have e:s.get? (seqLengthCF s ht)=none:=lengthSpecPA c s ht
    rw [e] at g;nomatch g
end Peanlib.SeqLength
