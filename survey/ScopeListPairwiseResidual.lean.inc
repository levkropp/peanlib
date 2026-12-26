
namespace Peanlib.ScopeListSum
universe u
theorem pairResidReversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside)
    (strict:SortStrict) (comp:VecComplement) (R:α→α→Prop) (l:List α) (h:l.Pairwise (Function.swap R)) : l.reverse.Pairwise R :=
  subPairReversePA shift unshift zero outside strict comp (Function.swap R) l h
theorem pairResidOfReversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside)
    (strict:SortStrict) (comp:VecComplement) (R:α→α→Prop) (l:List α) (h:l.reverse.Pairwise R) : l.Pairwise (Function.swap R) := by
  have e:=subPairReversePA shift unshift zero outside strict comp R l.reverse h
  rw [basicReverseInvPA shift zero comp] at e
  exact e
theorem pairResidTransPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop) [IsTrans α R]
    (l:List α) (a b:α) : (a::b::l).Pairwise R↔R a b ∧ (b::l).Pairwise R := by
  constructor
  · intro h
    cases h with
    | cons hh ht=>exact ⟨hh b ((basicConsMemPA shift unshift zero b b l).mpr (Or.inl rfl)),ht⟩
  · rintro ⟨hab,ht⟩
    apply List.Pairwise.cons _ ht
    intro x hx
    cases (basicConsMemPA shift unshift zero x b l).mp hx with
    | inl e=>exact e.symm ▸ hab
    | inr h=>
      cases ht with
      | cons hh _=>exact IsTrans.trans _ _ _ hab (hh x h)
theorem pairResidDecidePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop) [DecidableRel R]
    (l:List α) (h:l.Pairwise R) : l.Pairwise (fun a b=>decide (R a b)=true) := by
  apply (sortPairIndexPA shift unshift zero _ l).mpr
  intro i j hij
  exact decide_eq_true ((sortPairIndexPA shift unshift zero R l).mp h i j hij)
theorem pairResidPwFilterPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop) [DecidableRel R]
    (l:List α) (h:l.Pairwise R) : l.pwFilter R=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have ht:l.Pairwise R:=by cases h with | cons _ h=>exact h
    have eq:=ih ht
    change (if ∀ y∈l.pwFilter R,R a y then a::l.pwFilter R else l.pwFilter R)=a::l
    rw [eq]
    apply if_pos
    intro y hy
    obtain ⟨i,e⟩:=basicMemGetPA shift zero hy
    have h0:0<(a::l).length:=(nLtIff _ _).mp (zero _)
    have hi:i.val+1<(a::l).length:=(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr i.isLt))
    have he:=(sortPairIndexPA shift unshift zero R (a::l)).mp h ⟨0,h0⟩ ⟨i.val+1,hi⟩ ((nLtIff _ _).mp (zero i.val))
    exact e ▸ he
theorem pairNonemptyCF {α:Type u} (l:List α) (h:1<l.length) : l≠[] := fun e=>Nat.not_lt_zero _ (e ▸ h)
theorem pairSubRelCF {α:Type u} {R:α→α→Prop} {l r:List α} (s:l.Sublist r) (h:r.Pairwise R) : l.Pairwise R := by
  induction s with
  | slnil=>exact .nil
  | cons a s ih=>cases h with | cons _ h=>exact ih h
  | cons_cons a s ih=>
    cases h with
    | cons hh ht=>exact .cons (fun b hb=>hh b (subSubMemCF s hb)) (ih ht)
theorem pairInfixSubCF {α:Type u} {l r:List α} (h:l.IsInfix r) : l.Sublist r := by
  obtain ⟨p,s,e⟩:=h
  rw [←e]
  have h:=flattenSubAppendCF (flattenSubAppendCF (basicNilSubCF p) (List.Sublist.refl l)) (basicNilSubCF s)
  change (l++[]).Sublist _ at h
  rw [rotAppendNil] at h
  exact h
theorem pairTakeDropCF {α:Type u} (l:List α) (i:Nat) : l.take i++l.drop i=l := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact congrArg (List.cons a) (ih i)
theorem pairLastSnocCF {α:Type u} (l:List α) (a:α) (h:l++[a]≠[]) :
    (l++[a]).getLast h=a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have hn:l++[a]≠[]:=by cases l <;> intro h <;> cases h
    cases l with
    | nil=>rfl
    | cons c l=>exact ih hn
theorem pairResidEndPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop) (l:List α)
    (h:l.Pairwise R) (hb:1<l.length) : R (l.head (pairNonemptyCF l hb)) (l.getLast (pairNonemptyCF l hb)) := by
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hb)
  | cons a l=>
    cases l with
    | nil=>exact False.elim (Nat.lt_irrefl _ hb)
    | cons b l=>
      have h0:0<(a::b::l).length:=(nLtIff _ _).mp (zero _)
      have hlast:(a::b::l).length-1<(a::b::l).length:=Nat.lt_succ_self _
      have hpos:0<(a::b::l).length-1:=(nLtIff _ _).mp (zero _)
      have he:=(sortPairIndexPA shift unshift zero R (a::b::l)).mp h ⟨0,h0⟩ ⟨_,hlast⟩ hpos
      rw [basicLastReadPA unshift _ hlast] at he
      exact he
theorem pairResidInfixPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (R:α→α→Prop) :
    l.Pairwise R↔∀ (s:List α) (h:1<s.length),s.IsInfix l→R (s.head (pairNonemptyCF s h)) (s.getLast (pairNonemptyCF s h)) := by
  constructor
  · intro h s hb hi
    exact pairResidEndPA shift unshift zero R s (pairSubRelCF (pairInfixSubCF hi) h) hb
  · intro h
    induction l with
    | nil=>exact .nil
    | cons a l ih=>
      apply List.Pairwise.cons
      · intro b hb
        obtain ⟨i,e⟩:=basicMemGetPA shift zero hb
        let s:List α:=(a::l.take i.val)++[b]
        have hs:1<s.length:=by
          change 1<((a::l.take i.val)++[b]).length
          rw [rotAppendLen]
          exact (nLtIff _ _).mp (shift _ _ (zero _))
        have ht:l.take (i.val+1)=l.take i.val++[b]:=by rw [basicTakeStepPA unshift l i.val i.isLt,e]
        have hin:s.IsInfix (a::l):=by
          refine ⟨[],l.drop (i.val+1),?_⟩
          change a::(l.take i.val++[b])++l.drop (i.val+1)=a::l
          exact congrArg (List.cons a) (ht ▸ pairTakeDropCF l (i.val+1))
        have he:=h s hs hin
        change R a (s.getLast (pairNonemptyCF s hs)) at he
        rw [pairLastSnocCF] at he
        exact he
      · apply ih
        intro s hb hi
        obtain ⟨p,q,e⟩:=hi
        exact h s hb ⟨a::p,q,congrArg (List.cons a) e⟩
end Peanlib.ScopeListSum
