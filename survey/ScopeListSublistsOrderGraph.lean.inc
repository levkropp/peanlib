
namespace Peanlib.ScopeListSum
universe u v
theorem subPrimeConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) :
    (a::l).sublists'=l.sublists'++l.sublists'.map (List.cons a) := by
  rw [subPrimeFoldPA shift unshift zero (a::l),subPrimeFoldPA shift unshift zero l]
  exact subPrimeAuxMapPA shift zero a _ _
theorem subPrimeOriginPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l s:List α)
    (h:s∈l.sublists') : s.Sublist l := by
  induction l generalizing s with
  | nil=>
    rw [subPrimeNilPA shift zero] at h
    cases h with
    | head=>exact .slnil
    | tail _ h=>nomatch h
  | cons a l ih=>
    rw [subPrimeConsPA shift unshift zero] at h
    cases (basicAppendMemPA shift unshift zero outside _ _ s).mp h with
    | inl h=>exact .cons a (ih s h)
    | inr h=>
      obtain ⟨t,ht,e⟩:=(basicMapMemPA shift unshift zero (List.cons a) l.sublists' s).mp h
      subst s
      exact .cons_cons a (ih t ht)
theorem subPairAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside)
    {R:α→α→Prop} {l r:List α} (h:l.Pairwise R) (g:r.Pairwise R) (cross:∀ a∈l,∀ b∈r,R a b) : (l++r).Pairwise R := by
  induction h with
  | nil=>exact g
  | @cons a l hhead htail ih=>
    apply List.Pairwise.cons
    · intro x hx
      cases (basicAppendMemPA shift unshift zero outside l r x).mp hx with
      | inl h=>exact hhead _ h
      | inr h=>exact cross a (.head _) x h
    · exact ih (fun x hx=>cross x (.tail _ hx))
theorem subPairMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (R:α→α→Prop) (S:β→β→Prop) (f:α→β) (l:List α) (h:l.Pairwise R) (mono:∀ a b,R a b→S (f a) (f b)) :
    (l.map f).Pairwise S := by
  apply (sortPairIndexPA shift unshift zero S _).mpr
  intro i j hij
  have hi:i.val<l.length:=basicMapLengthCF f l ▸ i.isLt
  have hj:j.val<l.length:=basicMapLengthCF f l ▸ j.isLt
  have e:=(sortPairIndexPA shift unshift zero R l).mp h ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
  rw [←basicMapReadPA unshift f l i.val hi i.isLt,←basicMapReadPA unshift f l j.val hj j.isLt]
  exact mono _ _ e
theorem subSubMemCF {α:Type u} {s l:List α} (h:s.Sublist l) {a:α} (ha:a∈s) : a∈l := by
  induction h with
  | slnil=>nomatch ha
  | cons b h ih=>exact .tail _ (ih ha)
  | cons_cons b h ih=>cases ha with | head=>exact .head _ | tail _ ha=>exact .tail _ (ih ha)
theorem subPrimePairPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside)
    (R:α→α→Prop) (l:List α) (h:l.Pairwise R) : l.sublists'.Pairwise (List.Lex (Function.swap R)) := by
  induction h with
  | nil=>
    rw [subPrimeNilPA shift zero]
    exact List.Pairwise.cons (fun _ hm=>nomatch hm) List.Pairwise.nil
  | @cons a l hhead htail ih=>
    rw [subPrimeConsPA shift unshift zero]
    apply subPairAppendPA shift unshift zero outside ih
    · exact subPairMapPA shift unshift zero _ _ (List.cons a) _ ih (fun _ _ h=>List.Lex.cons h)
    · intro s hs t ht
      obtain ⟨q,hq,e⟩:=(basicMapMemPA shift unshift zero (List.cons a) l.sublists' t).mp ht
      subst t
      cases s with
      | nil=>exact List.Lex.nil
      | cons b s=>
        have hm:b∈l:=subSubMemCF (subPrimeOriginPA shift unshift zero outside l (b::s) hs) (.head _)
        exact List.Lex.rel (hhead b hm)
theorem subAllReversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (strict:SortStrict) (l:List α) : l.reverse.sublists=(l.sublists').map List.reverse := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [basicReverseConsPA shift zero strict,subAllConcatPA shift unshift zero,ih,subPrimeConsPA shift unshift zero,permAuxMapAppendCF]
    congr 1
    rw [←basicMapComposePA shift unshift zero,←basicMapComposePA shift unshift zero]
    exact basicMapCongrPA shift unshift zero l.sublists' _ _ (fun x _=>(basicReverseConsPA shift zero strict a x).symm)
theorem subPairReversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside)
    (strict:SortStrict) (comp:VecComplement) (R:α→α→Prop) (l:List α) (h:l.Pairwise R) : l.reverse.Pairwise (Function.swap R) := by
  induction h with
  | nil=>exact .nil
  | @cons a l hhead htail ih=>
    rw [basicReverseConsPA shift zero strict]
    have hp:([a]:List α).Pairwise (Function.swap R):=List.Pairwise.cons (fun _ hx=>nomatch hx) .nil
    apply subPairAppendPA shift unshift zero outside ih hp
    intro x hx y hy
    cases hy with
    | head=>exact hhead x (basicReverseMemPA shift unshift zero comp l x hx)
    | tail _ hy=>nomatch hy
theorem subAllPairPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside)
    (strict:SortStrict) (comp:VecComplement) (R:α→α→Prop) (l:List α) (h:l.Pairwise R) :
    l.sublists.Pairwise (fun a b=>List.Lex R a.reverse b.reverse) := by
  have e:=subAllReversePA shift unshift zero strict l.reverse
  rw [basicReverseInvPA shift zero comp] at e
  rw [e]
  apply subPairMapPA shift unshift zero (List.Lex R)
  · exact subPrimePairPA shift unshift zero outside (Function.swap R) l.reverse (subPairReversePA shift unshift zero outside strict comp R l h)
  · intro a b h
    rw [basicReverseInvPA shift zero comp,basicReverseInvPA shift zero comp]
    exact h
theorem subAllEmptyMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l:List α) :
    ([]:List α)∈l.sublists := by
  induction l with
  | nil=>rw [subAllNilPA shift zero];exact .head _
  | cons a l ih=>
    rw [subAllConsPA shift zero]
    exact (permFlatMemPA shift unshift zero outside (fun s=>[s,a::s]) l.sublists []).mpr ⟨[],ih,.head _⟩
theorem subSingletonMemSubCF {α:Type u} {a:α} {l:List α} (h:a∈l) : [a].Sublist l := by
  induction h with
  | head l=>exact .cons_cons _ (basicNilSubCF l)
  | tail b h ih=>exact .cons _ ih
theorem subSnocWitnessCF {α:Type u} (l:List α) : l=[]∨∃ t a,l=t++[a] := by
  induction l with
  | nil=>exact Or.inl rfl
  | cons a l ih=>
    cases ih with
    | inl h=>subst l;exact Or.inr ⟨[],a,rfl⟩
    | inr h=>obtain ⟨t,b,e⟩:=h;subst l;exact Or.inr ⟨a::t,b,rfl⟩
theorem subPureEmbedPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l:List α) :
    (l.map fun a=>[a]).Sublist l.sublists := by
  have core:∀ (k:Nat) (l:List α),l.length≤k→(l.map fun a=>[a]).Sublist l.sublists := by
    intro k
    induction k with
    | zero=>
      intro l h
      cases l with
      | nil=>rw [subAllNilPA shift zero];exact .cons [] .slnil
      | cons a l=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ k ih=>
      intro l h
      cases subSnocWitnessCF l with
      | inl e=>subst l;rw [subAllNilPA shift zero];exact .cons [] .slnil
      | inr hsnoc=>
        obtain ⟨t,a,rfl⟩:=hsnoc
        rw [subAllConcatPA shift unshift zero,permAuxMapAppendCF]
        rw [rotAppendLen] at h
        have ht:t.length≤k:=Nat.le_of_succ_le_succ h
        have hm:[a]∈t.sublists.map (fun s=>s++[a]):=(basicMapMemPA shift unshift zero _ _ _).mpr ⟨[],subAllEmptyMemPA shift unshift zero outside t,rfl⟩
        exact flattenSubAppendCF (ih t ht) (subSingletonMemSubCF hm)
  exact core l.length l (Nat.le_refl _)
end Peanlib.ScopeListSum
