namespace Peanlib.ScopeListSum
universe u
theorem splitChainConsCF {α:Type u} {R:α→α→Prop} (a:α) (l:List α) (h:∀ b∈l.head?,R a b) (hl:l.IsChain R) :
    (a::l).IsChain R := by
  cases l with
  | nil=>exact List.IsChain.singleton a
  | cons b l=>exact List.IsChain.cons_cons (h b rfl) hl
theorem splitChainTailCF {α:Type u} {R:α→α→Prop} {a:α} {l:List α} (h:(a::l).IsChain R) : l.IsChain R := by
  cases h with | singleton=>exact List.IsChain.nil | cons_cons _ h=>exact h
theorem splitChainFirstCF {α:Type u} {R:α→α→Prop} {a b:α} {l:List α} (h:(a::b::l).IsChain R) : R a b := by
  cases h with | cons_cons h _=>exact h
theorem splitChainAppendOneCF {α:Type u} {R:α→α→Prop} (l:List α) (a:α) (h:l≠[]) (hl:l.IsChain R) (hr:R (l.getLast h) a) : (l++[a]).IsChain R := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons b l ih=>
    cases l with
    | nil=>exact List.IsChain.cons_cons hr (List.IsChain.singleton a)
    | cons c l=>exact List.IsChain.cons_cons (splitChainFirstCF hl) (ih (fun h=>nomatch h) (splitChainTailCF hl) hr)
theorem splitRevLastCF {α:Type u} (a:α) (l:List α) :
    (a::l).reverse.getLast (splitRevConsNonemptyCF a l)=a := by
  have e:=rotReverseCons a l
  have h:∀ (x y:List α),x=y→∀ hx:x≠[],∀ hy:y≠[],x.getLast hx=y.getLast hy:=by intro x y e;cases e;intro _ _;rfl
  exact (h _ _ e _ (splitAppendNeCF l.reverse [a] (fun e=>nomatch e))).trans (splitLastAppendCF l.reverse [a] (fun e=>nomatch e))
theorem splitChainReverseCF {α:Type u} {R:α→α→Prop} {l:List α} (h:l.IsChain R) :
    l.reverse.IsChain (fun a b=>R b a) := by
  induction h with
  | nil=>exact List.IsChain.nil
  | singleton a=>exact List.IsChain.singleton a
  | @cons_cons a b l hab htail ih=>
    rw [rotReverseCons]
    apply splitChainAppendOneCF (R:=fun x y=>R y x) (b::l).reverse a (splitRevConsNonemptyCF b l) ih
    exact (splitRevLastCF b l).symm ▸ hab
theorem splitLoopMemChainPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Bool) (l:List α) (a:α) (g m:List α)
    (hga:∀ b∈g.head?,r b a=true) (hg:g.IsChain (fun y x=>r x y=true)) (hm:m∈List.splitBy.loop r l a g []) :
    m.IsChain (fun x y=>r x y=true) := by
  induction l generalizing a g with
  | nil=>
    have e:m=(a::g).reverse:=(basicSingletonMemPA shift unshift zero m _).mp hm
    exact e.symm ▸ splitChainReverseCF (splitChainConsCF (R:=fun y x=>r x y=true) a g hga hg)
  | cons b l ih=>
    change m∈(match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse]) at hm
    cases e:r a b
    case true=>
      rw [e] at hm
      apply ih b (a::g) _ (splitChainConsCF (R:=fun y x=>r x y=true) a g hga hg) hm
      intro c hc
      have he:a=c:=Option.some.inj hc
      exact he ▸ e
    case false=>
      rw [e,splitLoopAccPA shift zero r l b [] [(a::g).reverse]] at hm
      cases (basicConsMemPA shift unshift zero m _ _).mp hm with
      | inl eq=>exact eq.symm ▸ splitChainReverseCF (splitChainConsCF (R:=fun y x=>r x y=true) a g hga hg)
      | inr hm=>exact ih b [] (fun _ h=>nomatch h) List.IsChain.nil hm
theorem splitMemChainPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Bool) (l m:List α) (h:m∈l.splitBy r) : m.IsChain (fun x y=>r x y=true) := by
  cases l with | nil=>nomatch h | cons a l=>exact splitLoopMemChainPA shift unshift zero r l a [] m (fun _ h=>nomatch h) List.IsChain.nil h
abbrev splitBoundary {α:Type u} (r:α→α→Bool) (l m:List α) := ∃ (hl:l≠[]) (hm:m≠[]),r (l.getLast hl) (m.head hm)=false
theorem splitHeadAppendCF {α:Type u} (l r:List α) (hl:l≠[]) : (l++r).head (splitAppendLeftNeCF l r hl)=l.head hl := by
  cases l with | nil=>exact False.elim (hl rfl) | cons a l=>rfl
theorem splitBoundaryEqCF {α:Type u} (r:α→α→Bool) (l m q:List α) (e:m=q) (h:splitBoundary r l m) : splitBoundary r l q := e ▸ h
theorem splitBoundaryGrowCF {α:Type u} (r:α→α→Bool) (l m:List α) (a:α) (h:splitBoundary r l m) : splitBoundary r l (m++[a]) := by
  obtain ⟨hl,hm,hr⟩:=h
  exact ⟨hl,splitAppendLeftNeCF m [a] hm,(splitHeadAppendCF m [a] hm).symm ▸ hr⟩
theorem splitLoopBoundaryPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Bool) (l:List α) (a:α) (g:List α) (gs:List (List α))
    (hne:[]∉gs) (hgs:gs.IsChain (fun b a=>splitBoundary r a b)) (hga:∀ m∈gs.head?,splitBoundary r m (g.reverse++[a])) :
    (List.splitBy.loop r l a g gs).IsChain (splitBoundary r) := by
  induction l generalizing a g gs with
  | nil=>
    change ((a::g).reverse::gs).reverse.IsChain _
    apply splitChainReverseCF
    apply splitChainConsCF _ _ _ hgs
    intro m hm
    exact (rotReverseCons a g).symm ▸ hga m hm
  | cons b l ih=>
    change (match r a b with | true=>List.splitBy.loop r l b (a::g) gs | false=>List.splitBy.loop r l b [] ((a::g).reverse::gs)).IsChain _
    cases e:r a b
    case true=>
      apply ih b (a::g) gs hne hgs
      intro m hm
      exact (rotReverseCons a g).symm ▸ splitBoundaryGrowCF r m (g.reverse++[a]) b (hga m hm)
    case false=>
      apply ih b [] ((a::g).reverse::gs)
      · intro h
        cases (basicConsMemPA shift unshift zero [] _ _).mp h with
        | inl eq=>exact splitRevConsNonemptyCF a g eq.symm
        | inr hm=>exact hne hm
      · apply splitChainConsCF _ _ _ hgs
        intro m hm
        exact (rotReverseCons a g).symm ▸ hga m hm
      · intro m hm
        have eq:(a::g).reverse=m:=Option.some.inj hm
        subst m
        refine ⟨splitRevConsNonemptyCF a g,(fun h=>nomatch h),?_⟩
        rw [splitRevLastCF]
        exact e
theorem splitBoundaryPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Bool) (l:List α) :
    (l.splitBy r).IsChain (splitBoundary r) := by
  cases l with
  | nil=>exact List.IsChain.nil
  | cons a l=>exact splitLoopBoundaryPA shift unshift zero r l a [] [] (fun h=>nomatch h) List.IsChain.nil (fun _ h=>nomatch h)
end Peanlib.ScopeListSum
