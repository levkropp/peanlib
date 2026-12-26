namespace Peanlib.SeqFinite
open Stream' Stream'.Seq Peanlib.ScopeListSum Peanlib.SeqPrefix Peanlib.SeqLength
universe u
abbrev Cert := type_of% Replay.exportedNegative

theorem prefixCert (c:Cert) : Peanlib.SeqPrefix.Cert := fun h=>c (fun a _=>a h)
theorem findCert (c:Cert) : Peanlib.FinPredicate.Cert := fun h=>c (fun _ b=>b h)

theorem takeLengthEqPA (c:Cert) {α:Type u} (s:Seq α) (n:Nat) (h:∀ h:s.Terminates,n≤seqLengthCF s h) : (s.take n).length=n := by
  apply Nat.le_antisymm (takeLenPA (prefixCert c) n s)
  apply Nat.le_of_not_gt
  intro hlt
  let k:=(s.take n).length
  have rd: (s.take n).rotGetOpt k=(if k<n then s.get? k else none):=takeReadPA (prefixCert c) k n s
  rw [if_pos hlt] at rd
  have e:s.get? k=none:=rd.symm.trans (basicOptEndPA (sShift (prefixCert c)) (sZero (prefixCert c)) (s.take n))
  let ht:s.Terminates:=⟨k,e⟩
  exact Nat.not_lt_of_ge (Nat.le_trans (h ht) (lengthBoundPA (findCert c) s ht k e)) hlt

noncomputable def seqToListCF {α:Type u} (s:Seq α) (h:s.Terminates) : List α := s.take (seqLengthCF s h)

theorem lengthToListPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) : (seqToListCF s h).length=seqLengthCF s h :=
  takeLengthEqPA c s (seqLengthCF s h) (fun _=>Nat.le_refl _)

theorem readToListPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) : (seqToListCF s h).rotGetOpt n=s.get? n := by
  change (s.take (seqLengthCF s h)).rotGetOpt n=s.get? n
  rw [takeReadPA (prefixCert c)]
  by_cases e:n<seqLengthCF s h
  · rw [if_pos e]
  · rw [if_neg e]
    exact (stableCF s (Nat.le_of_not_gt e) (lengthSpecPA (findCert c) s h)).symm

theorem toListOfListPA (c:Cert) {α:Type u} (l:List α) : seqToListCF (seqOfListCF (prefixCert c) l) (ofListTerminatesPA (prefixCert c) l)=l := by
  apply basicExtOptPA (sShift (prefixCert c)) (sZero (prefixCert c)) (sLEShift (prefixCert c)) (sLEUnshift (prefixCert c)) _ _
  intro i _
  exact readToListPA c _ _ i

theorem toListNilPA (c:Cert) (α:Type u) : seqToListCF (Stream'.Seq.nil:Seq α) (nilTermCF α)=[] := by
  unfold seqToListCF
  rw [lengthNilPA (findCert c)]
  rfl

theorem listLastReadPA (c:Cert) {α:Type u} (l:List α) : l.getLast?=l.rotGetOpt (l.length-1) := by
  cases l with
  | nil=>rfl
  | cons a l=>exact basicLastOptReadPA (sUnshift (prefixCert c)) (a::l) (fun h=>(nomatch h))

theorem lastToListPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) : (seqToListCF s h).getLast?=s.get? (seqLengthCF s h-1) :=
  (listLastReadPA c (seqToListCF s h)).trans ((congrArg (fun n=>(seqToListCF s h).rotGetOpt (n-1)) (lengthToListPA c s h)).trans (readToListPA c s h _))
end Peanlib.SeqFinite
