namespace Peanlib.ScopeListSum
open Peanlib.ListPermRecClean
universe u
theorem permReverseCF {α:Type u} (l:List α) : l.reverse.Perm l := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    rw [rotReverseCons]
    have p:(l.reverse++[a]).Perm (l++[a]):=ih.append_right _
    exact p.trans ((permAppendCommCF l [a]))
theorem permSnocCF {α:Type u} (l:List α) : l=[] ∨ ∃ pre a,l=pre++[a] := by
  induction l with
  | nil=>exact Or.inl rfl
  | cons a l ih=>
    cases ih with
    | inl e=>exact Or.inr ⟨[],a,congrArg (List.cons a) e⟩
    | inr h=>obtain ⟨pre,b,e⟩:=h;exact Or.inr ⟨a::pre,b,congrArg (List.cons a) e⟩
theorem permEquivalentBoundPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (l:List α) (h:l.length<n) :
    (permCF l).Perm l.permutations' := by
  induction n generalizing l with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    cases permSnocCF l with
    | inl e=>
      subst l
      have en:permCF ([]:List α)=[[]]:=congrArg (List.cons []) (auxNil [])
      rw [en]
      exact List.Perm.refl _
    | inr hsnoc=>
      obtain ⟨pre,a,e⟩:=hsnoc
      subst l
      have hl:pre.length+1<n+1:=rotAppendLen pre [a] ▸ h
      have hn:pre.length<n:=(nLtIff _ _).mp (unshift n pre.length ((nLtIff _ _).mpr hl))
      have hr:pre.reverse.length<n:=(rotRevLen pre).symm ▸ hn
      have hp1:=ih pre hn
      have hp2: (permCF pre.reverse).Perm pre.permutations':=(ih pre.reverse hr).trans (permPrimeTransportPA shift unshift zero (permReverseCF pre))
      rw [permAppendPA shift unshift zero,auxCons,auxNil,permAuxFoldPA shift unshift zero,rotAppendNil]
      apply (permAppendCommCF _ _).trans
      apply ((permFlatRightCF (fun x=>(List.permutationsAux2 a [] [] x id).2) hp2).append (permMapCF (fun x=>x++[a]) hp1)).trans
      have hsplit : ((pre.permutations').flatMap (fun x=>(List.permutations'Aux a x))).Perm
          (((pre.permutations').flatMap (fun x=>(List.permutationsAux2 a [] [] x id).2))++(pre.permutations').map (fun x=>x++[a])) := by
        have h0:=permFlatSplitCF pre.permutations' (fun x=>(List.permutationsAux2 a [] [] x id).2) (fun x=>[x++[a]])
        rw [permFlatSingletonCF] at h0
        apply List.Perm.trans (List.Perm.of_eq ?_) h0
        apply permFlatMapCongrCF
        intro x
        rw [permAuxPrimeEqPA shift unshift zero,permAuxSecondAppendPA shift unshift zero]
      apply hsplit.symm.trans
      exact permPrimeTransportPA shift unshift zero (permAppendCommCF [a] pre)
theorem permEquivalentPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    (permCF l).Perm l.permutations' := permEquivalentBoundPA shift unshift zero (l.length+1) l (Nat.lt_succ_self _)
theorem permPrimeMemIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (s t:List α) :
    s∈t.permutations' ↔ s.Perm t := by
  constructor
  · intro h
    exact (permMemIffPA shift unshift zero outside s t).mp (permMemPA shift unshift zero (permEquivalentPA shift unshift zero t).symm s h)
  · intro h
    exact permMemPA shift unshift zero (permEquivalentPA shift unshift zero t) s ((permMemIffPA shift unshift zero outside s t).mpr h)
theorem permEffTransportPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {s t:List α} (p:s.Perm t) :
    (permCF s).Perm (permCF t) :=
  (permEquivalentPA shift unshift zero s).trans ((permPrimeTransportPA shift unshift zero p).trans (permEquivalentPA shift unshift zero t).symm)
theorem permEffTransportIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (s t:List α) :
    (permCF s).Perm (permCF t) ↔ s.Perm t := by
  constructor
  · intro h
    exact (permMemIffPA shift unshift zero outside s t).mp (permMemPA shift unshift zero h s (List.Mem.head _))
  · exact permEffTransportPA shift unshift zero
theorem permPrimeTransportIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (s t:List α) :
    s.permutations'.Perm t.permutations' ↔ s.Perm t := by
  constructor
  · intro h
    exact (permPrimeMemIffPA shift unshift zero outside s t).mp (permMemPA shift unshift zero h s ((permPrimeMemIffPA shift unshift zero outside s s).mpr (List.Perm.refl _)))
  · exact permPrimeTransportPA shift unshift zero
end Peanlib.ScopeListSum
