namespace Peanlib.ScopeListSum
universe u
theorem splitChainSuffixCF {α:Type u} {R:α→α→Prop} (l m:List α) (h:(l++m).IsChain R) : m.IsChain R := by
  induction l with
  | nil=>exact h
  | cons a l ih=>exact ih (splitChainTailCF h)
theorem splitLastOptCF {α:Type u} (l:List α) (h:l≠[]) : l.getLast?=some (l.getLast h) := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>cases l with | nil=>rfl | cons b l=>exact ih (fun h=>nomatch h)
theorem splitHeadOptCF {α:Type u} (l:List α) (h:l≠[]) : l.head?=some (l.head h) := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl
theorem splitLoopAppendPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Bool) (l g m:List α) (a:α)
    (h:(g.reverse++a::l).IsChain (fun x y=>r x y=true))
    (ha:∀ x∈m.head?,r ((a::l).getLast (fun e=>nomatch e)) x=false) :
    List.splitBy.loop r (l++m) a g []=(g.reverse++a::l)::m.splitBy r := by
  induction l generalizing a g with
  | nil=>
    cases m with
    | nil=>exact congrArg (fun x=>[x]) (rotReverseCons a g)
    | cons b m=>
      have e:r a b=false:=ha b rfl
      change (match r a b with | true=>List.splitBy.loop r m b (a::g) [] | false=>List.splitBy.loop r m b [] [(a::g).reverse])=(g.reverse++[a])::List.splitBy.loop r m b [] []
      rw [e,splitLoopAccPA shift zero r m b [] [(a::g).reverse]]
      exact congrArg (fun x=>x::List.splitBy.loop r m b [] []) (rotReverseCons a g)
  | cons b l ih=>
    have e:r a b=true:=splitChainFirstCF (R:=fun x y:α=>r x y=true) (splitChainSuffixCF g.reverse (a::b::l) h)
    have he:((a::g).reverse++b::l)=g.reverse++a::b::l := by rw [rotReverseCons,basicAppendAssocPA shift zero];rfl
    change (match r a b with | true=>List.splitBy.loop r (l++m) b (a::g) [] | false=>List.splitBy.loop r (l++m) b [] [(a::g).reverse])=(g.reverse++a::b::l)::m.splitBy r
    rw [e]
    exact (ih (a::g) b (he.symm ▸ h) ha).trans (congrArg (fun x=>x::m.splitBy r) he)
theorem splitByAppendChainPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Bool) (l m:List α) (hn:l≠[])
    (h:l.IsChain (fun x y=>r x y=true)) (ha:∀ x∈m.head?,r (l.getLast hn) x=false) :
    (l++m).splitBy r=l::m.splitBy r := by
  cases l with
  | nil=>exact False.elim (hn rfl)
  | cons a l=>exact splitLoopAppendPA shift zero r l [] m a h ha
theorem splitByOneChainPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Bool) (l:List α) (hn:l≠[]) (h:l.IsChain (fun x y=>r x y=true)) :
    l.splitBy r=[l] := by
  have e:=splitByAppendChainPA shift zero r l [] hn h (fun _ h=>nomatch h)
  rw [rotAppendNil l] at e
  exact e
theorem splitByReconstructPA {α:Type u} (shift:VecShift) (_unshift:VecUnshift) (zero:VecZero) (r:α→α→Bool) (l:List (List α))
    (hn:[]∉l) (hc:∀ m∈l,m.IsChain (fun x y=>r x y=true)) (hb:l.IsChain (splitBoundary r)) :
    l.flatten.splitBy r=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have ha:a≠[]:=fun e=>hn (e ▸ List.Mem.head _)
    have hn':[]∉l:=fun h=>hn (List.Mem.tail _ h)
    have hc':∀ m∈l,m.IsChain (fun x y=>r x y=true):=fun m h=>hc m (List.Mem.tail _ h)
    have hb':l.IsChain (splitBoundary r):=splitChainTailCF hb
    have hd:∀ x∈l.flatten.head?,r (a.getLast ha) x=false := by
      cases l with
      | nil=>intro _ hm;nomatch hm
      | cons b l=>
        have hbn:b≠[]:=fun e=>hn' (e ▸ List.Mem.head _)
        obtain ⟨ha0,hb0,e⟩:=splitChainFirstCF hb
        intro x hx
        have he:(b++l.flatten).head (splitAppendLeftNeCF b l.flatten hbn)=x:=Option.some.inj ((splitHeadOptCF (b++l.flatten) (splitAppendLeftNeCF b l.flatten hbn)).symm.trans hx)
        have he2:b.head hbn=x:=(splitHeadAppendCF b l.flatten hbn).symm.trans he
        exact he2 ▸ e
    change (a++l.flatten).splitBy r=a::l
    rw [splitByAppendChainPA shift zero r a l.flatten ha (hc a (List.Mem.head _)) hd,ih hn' hc' hb']
theorem splitByCharacterPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Bool) (m:List α) (l:List (List α)) :
    m.splitBy r=l ↔ m=l.flatten ∧ []∉l ∧ (∀ q∈l,q.IsChain (fun x y=>r x y=true)) ∧ l.IsChain (splitBoundary r) := by
  constructor
  · intro e;subst l
    exact ⟨(splitFlattenPA shift zero r m).symm,splitNoEmptyPA shift unshift zero r m,fun q h=>splitMemChainPA shift unshift zero r m q h,splitBoundaryPA shift unshift zero r m⟩
  · rintro ⟨e,hn,hc,hb⟩
    rw [e]
    exact splitByReconstructPA shift unshift zero r l hn hc hb
theorem splitChainConcatCF {α:Type u} {R:α→α→Prop} (l m:List α) (hl:l≠[]) (hm:m≠[]) (hc:l.IsChain R) (hd:m.IsChain R)
    (h:R (l.getLast hl) (m.head hm)) : (l++m).IsChain R := by
  induction l with
  | nil=>exact False.elim (hl rfl)
  | cons a l ih=>
    cases l with
    | nil=>
      apply splitChainConsCF a m _ hd
      intro b hb
      have he:m.head hm=b:=Option.some.inj ((splitHeadOptCF m hm).symm.trans hb)
      exact he ▸ h
    | cons b l=>exact List.IsChain.cons_cons (splitChainFirstCF hc) (ih (fun e=>nomatch e) (splitChainTailCF hc) h)
theorem splitFlattenAppendCF {α:Type u} (l m:List (List α)) : (l++m).flatten=l.flatten++m.flatten := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change a++(l++m).flatten=(a++l.flatten)++m.flatten;rw [ih,rotAppendAssoc]
theorem splitByAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (r:α→α→Bool) (l m:List α)
    (ha:∀ x∈l.getLast?,∀ y∈m.head?,r x y=false) :
    (l++m).splitBy r=l.splitBy r++m.splitBy r := by
  cases l with
  | nil=>rfl
  | cons a l=>
    cases m with
    | nil=>rw [rotAppendNil (a::l),show ([]:List α).splitBy r=[] from rfl,rotAppendNil]
    | cons b m=>
      let s:=(a::l).splitBy r
      let t:=(b::m).splitBy r
      have hs:s≠[]:=splitNeNilCF r (a::l) (fun e=>nomatch e)
      have ht:t≠[]:=splitNeNilCF r (b::m) (fun e=>nomatch e)
      apply (splitByCharacterPA shift unshift zero r ((a::l)++b::m) (s++t)).mpr
      refine ⟨?_,?_,?_,?_⟩
      · rw [splitFlattenAppendCF]
        exact (congrArg₂ List.append (splitFlattenPA shift zero r (a::l)) (splitFlattenPA shift zero r (b::m))).symm
      · intro h
        cases (basicAppendMemPA shift unshift zero outside s t []).mp h with
        | inl h=>exact splitNoEmptyPA shift unshift zero r (a::l) h
        | inr h=>exact splitNoEmptyPA shift unshift zero r (b::m) h
      · intro q h
        cases (basicAppendMemPA shift unshift zero outside s t q).mp h with
        | inl h=>exact splitMemChainPA shift unshift zero r (a::l) q h
        | inr h=>exact splitMemChainPA shift unshift zero r (b::m) q h
      · apply splitChainConcatCF s t hs ht (splitBoundaryPA shift unshift zero r (a::l)) (splitBoundaryPA shift unshift zero r (b::m))
        refine ⟨splitNestedLastNECF r (a::l) (fun e=>nomatch e),splitNestedHeadNECF r (b::m) (fun e=>nomatch e),?_⟩
        rw [splitLastPA shift zero r (a::l) (fun e=>nomatch e),splitHeadPA shift zero r (b::m) (fun e=>nomatch e)]
        exact ha _ (splitLastOptCF (a::l) (fun e=>nomatch e)) _ (splitHeadOptCF (b::m) (fun e=>nomatch e))
theorem splitByAppendConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (r:α→α→Bool) (l m:List α) (a:α)
    (h:∀ x∈l.getLast?,r x a=false) : (l++a::m).splitBy r=l.splitBy r++(a::m).splitBy r := by
  apply splitByAppendPA shift unshift zero outside r l (a::m)
  intro x hx y hy
  exact (Option.some.inj hy) ▸ h x hx
end Peanlib.ScopeListSum
