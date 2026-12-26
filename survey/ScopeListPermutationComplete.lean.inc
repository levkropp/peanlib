namespace Peanlib.ScopeListSum
open Peanlib.ListPermRecClean
universe u
-- Constructive distinguished-occurrence cancellation, following Init/Data/List/Perm.lean
-- (Apache-2.0), replacing its proposition rewrites and subset inference by indexed PA witnesses.
theorem permInvPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) {a:α} {l1 l2 r1 r2:List α} :
    (l1++a::r1).Perm (l2++a::r2) → (l1++r1).Perm (l2++r2) := by
  suffices ∀ s1 s2 (_:s1.Perm s2) {l1 l2 r1 r2:List α}, l1++a::r1=s1 → l2++a::r2=s2 → (l1++r1).Perm (l2++r2) from (this _ _ · rfl rfl)
  intro s1 s2 p
  induction p using List.Perm.recOnSwap' with intro l1 l2 r1 r2 e1 e2
  | nil=>cases l1 <;> cases e1
  | cons x p IH=>
    cases l1 <;> cases l2 <;> dsimp at e1 e2 <;> injections <;> subst_vars
    · exact p
    · exact p.trans List.perm_middle
    · exact List.perm_middle.symm.trans p
    · exact (IH rfl rfl).cons _
  | swap' x y p IH=>
    obtain _ | ⟨y,_ | ⟨z,l1⟩⟩:=l1
    <;> obtain _ | ⟨u,_ | ⟨v,l2⟩⟩:=l2
    <;> dsimp at e1 e2 <;> injections <;> subst_vars
    <;> try exact p.cons _
    · exact (p.trans List.perm_middle).cons u
    · exact ((p.trans List.perm_middle).cons _).trans (List.Perm.swap _ _ _)
    · exact (List.perm_middle.symm.trans p).cons y
    · exact (List.Perm.swap _ _ _).trans ((List.perm_middle.symm.trans p).cons u)
    · exact (IH rfl rfl).swap' _ _
  | trans p1 p2 IH1 IH2=>
    subst e1 e2
    have ha:a∈l1++a::r1:=(basicAppendMemPA shift unshift zero outside l1 (a::r1) a).mpr (Or.inr (List.Mem.head _))
    obtain ⟨l2,r2,rfl⟩:=List.append_of_mem (permMemPA shift unshift zero p1 a ha)
    exact (IH1 rfl rfl).trans (IH2 rfl rfl)
theorem permConsInvPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) {a:α} {l r:List α} (p:(a::l).Perm (a::r)) : l.Perm r :=
  permInvPA shift unshift zero outside (l1:=[]) (l2:=[]) p
theorem permLengthCF {α:Type u} {l r:List α} (p:l.Perm r) : l.length=r.length := by
  induction p with
  | nil=>rfl
  | cons a p ih=>exact congrArg Nat.succ ih
  | swap=>rfl
  | trans p1 p2 ih1 ih2=>exact ih1.trans ih2
theorem permNilEqCF {α:Type u} {l:List α} (p:l.Perm []) : l=[] := by
  have e:=permLengthCF p
  cases l with
  | nil=>rfl
  | cons a l=>nomatch e
theorem permMemberFromAuxCF {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (is l:List α)
    (H:l.Perm ([]++is)→(∃ ts':List α,ts'.Perm [] ∧ l=ts'++is) ∨ l∈permAuxCF is []) (p:l.Perm is) : l∈permCF is := by
  cases H p with
  | inl h=>
    obtain ⟨ts,h,e⟩:=h
    have ht:=permNilEqCF h
    subst ts
    exact (basicConsMemPA shift unshift zero l is _).mpr (Or.inl e)
  | inr h=>exact (basicConsMemPA shift unshift zero l is _).mpr (Or.inr h)
-- Induction over the efficient enumeration recursor, guided by the actual PA-indexed insertion membership.
theorem permAuxCompletePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (ts is:List α) :
    ∀ l,l.Perm (is++ts) → (∃ is':List α,is'.Perm is ∧ l=is'++ts) ∨ l∈permAuxCF ts is := by
  apply recCF (C:=fun ts is=>∀ l,l.Perm (is++ts) → (∃ is':List α,is'.Perm is ∧ l=is'++ts) ∨ l∈permAuxCF ts is)
  · intro is l p
    rw [rotAppendNil is] at p
    exact Or.inl ⟨l,p,(rotAppendNil l).symm⟩
  · intro t ts is IH1 IH2 l p
    cases IH1 l (p.trans List.perm_middle) with
    | inl h=>
      obtain ⟨is',p',e⟩:=h
      subst l
      have hm:t∈is':=permMemPA shift unshift zero p'.symm t (List.Mem.head _)
      obtain ⟨l1,l2,e⟩:=List.append_of_mem hm
      subst is'
      have p0:(l1++l2).Perm is:=permConsInvPA shift unshift zero outside (List.perm_middle.symm.trans p')
      cases l2 with
      | nil=>
        apply Or.inl
        have pp:l1.Perm is := (rotAppendNil l1) ▸ p0
        exact ⟨l1,pp,rotAppendAssoc l1 [t] ts⟩
      | cons a l2=>
        apply Or.inr
        rw [auxCons]
        apply (permAuxFoldMemPA shift unshift zero outside t ts _ _ _).mpr
        apply Or.inr
        exact ⟨l1,a::l2,permMemberFromAuxCF shift unshift zero is _ (IH2 _) p0,(fun h=>nomatch h),rfl⟩
    | inr h=>
      apply Or.inr
      rw [auxCons]
      exact (permAuxFoldMemPA shift unshift zero outside t ts _ _ l).mpr (Or.inl h)
theorem permCompletePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (q l:List α) (p:q.Perm l) : q∈permCF l :=
  permMemberFromAuxCF shift unshift zero l q (permAuxCompletePA shift unshift zero outside l [] q) p
theorem permMemIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (q l:List α) :
    q∈permCF l ↔ q.Perm l := ⟨permSoundPA shift unshift zero outside l q,permCompletePA shift unshift zero outside q l⟩
theorem permPairListCF {α:Type u} (a b:α) : permCF [a,b]=[[a,b],[b,a]] := by
  unfold permCF
  rw [auxCons]
  have en:permCF ([]:List α)=[[]]:=congrArg (List.cons []) (auxNil [])
  rw [en]
  change [a,b]::permAuxCF [b] [a]=_
  rw [auxCons,auxNil]
  have eo:permCF [a]=[[a]]:=by
    unfold permCF
    rw [auxCons,auxNil,en]
    rfl
  rw [eo]
  rfl
theorem permPairPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (a b:α) (l:List α) :
    l.Perm [a,b] ↔ l=[a,b] ∨ l=[b,a] := by
  apply (permMemIffPA shift unshift zero outside l [a,b]).symm.trans
  rw [permPairListCF]
  constructor
  · intro h
    cases (basicConsMemPA shift unshift zero l [a,b] _).mp h with
    | inl h=>exact Or.inl h
    | inr h=>exact Or.inr ((basicSingletonMemPA shift unshift zero l [b,a]).mp h)
  · intro h
    apply (basicConsMemPA shift unshift zero l [a,b] _).mpr
    cases h with
    | inl h=>exact Or.inl h
    | inr h=>exact Or.inr ((basicSingletonMemPA shift unshift zero l [b,a]).mpr h)
end Peanlib.ScopeListSum
