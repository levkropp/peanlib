namespace Peanlib.ScopeListSum
universe u
theorem splitLoopAccCF {α:Type u} (r:α→α→Bool) (l:List α) (a:α) (g:List α) (gs:List (List α)) :
    List.splitBy.loop r l a g gs=gs.reverse++List.splitBy.loop r l a g [] := by
  induction l generalizing a g gs with
  | nil=>exact rotReverseCons _ _
  | cons b l ih=>
    change (match r a b with | true=>List.splitBy.loop r l b (a::g) gs | false=>List.splitBy.loop r l b [] ((a::g).reverse::gs)) =
       gs.reverse++(match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse])
    cases e:r a b
    case true=>exact ih b (a::g) gs
    case false=>
      rw [ih b [] ((a::g).reverse::gs),ih b [] [(a::g).reverse],rotReverseCons]
      exact rotAppendAssoc gs.reverse [(a::g).reverse] _
theorem splitLoopNeNilCF {α:Type u} (r:α→α→Bool) (l:List α) (a:α) (g:List α) (gs:List (List α)) :
    List.splitBy.loop r l a g gs≠[] := by
  induction l generalizing a g gs with
  | nil=>exact splitRevConsNonemptyCF _ _
  | cons b l ih=>
    change (match r a b with | true=>List.splitBy.loop r l b (a::g) gs | false=>List.splitBy.loop r l b [] ((a::g).reverse::gs))≠[]
    cases e:r a b
    case true=>exact ih b (a::g) gs
    case false=>exact ih b [] ((a::g).reverse::gs)
theorem splitNeNilCF {α:Type u} (r:α→α→Bool) (l:List α) (h:l≠[]) : l.splitBy r≠[] := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>exact splitLoopNeNilCF r l a [] []
theorem splitMemConsCF {α:Type u} {x a:α} {l:List α} (h:x∈a::l) : x=a ∨ x∈l := by
  cases h with | head=>exact Or.inl rfl | tail _ h=>exact Or.inr h
theorem splitLoopNoEmptyCF {α:Type u} (r:α→α→Bool) (l:List α) (a:α) (g:List α) :
    []∉List.splitBy.loop r l a g [] := by
  induction l generalizing a g with
  | nil=>
    change []∉[(a::g).reverse]
    intro h;cases splitMemConsCF h with | inl e=>exact splitRevConsNonemptyCF a g e.symm | inr h=>nomatch h
  | cons b l ih=>
    change []∉(match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse])
    cases e:r a b
    case true=>exact ih b (a::g)
    case false=>
      rw [splitLoopAccCF r l b [] [(a::g).reverse]]
      intro h
      cases splitMemConsCF h with
      | inl e=>exact splitRevConsNonemptyCF a g e.symm
      | inr h=>exact ih b [] h
theorem splitNoEmptyCF {α:Type u} (r:α→α→Bool) (l:List α) : []∉l.splitBy r := by
  cases l with | nil=>intro h;nomatch h | cons a l=>exact splitLoopNoEmptyCF r l a []
theorem splitHeadMemCF {α:Type u} (l:List α) (h:l≠[]) : l.head h∈l := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>exact List.Mem.head _
theorem splitLastMemCF {α:Type u} (l:List α) (h:l≠[]) : l.getLast h∈l := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>exact List.Mem.head _
    | cons b l=>exact List.Mem.tail a (ih (fun h=>nomatch h))
theorem splitNestedHeadNECF {α:Type u} (r:α→α→Bool) (l:List α) (h:l≠[]) :
    (l.splitBy r).head (splitNeNilCF r l h)≠[] :=
  fun e=>splitNoEmptyCF r l (e ▸ splitHeadMemCF _ _)
theorem splitNestedLastNECF {α:Type u} (r:α→α→Bool) (l:List α) (h:l≠[]) :
    (l.splitBy r).getLast (splitNeNilCF r l h)≠[] :=
  fun e=>splitNoEmptyCF r l (e ▸ splitLastMemCF _ _)
theorem splitAppendNeCF {α:Type u} (l r:List α) (hr:r≠[]) : l++r≠[] := by
  cases l with | nil=>exact hr | cons a l=>intro h;nomatch h
theorem splitAppendLeftNeCF {α:Type u} (l r:List α) (hl:l≠[]) : l++r≠[] := by
  cases l with | nil=>exact False.elim (hl rfl) | cons a l=>intro h;nomatch h
theorem splitFlattenNeCF {α:Type u} (l:List (List α)) (h:l≠[]) (hn:[]∉l) : l.flatten≠[] := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>exact splitAppendLeftNeCF a l.flatten (fun e=>hn (e ▸ List.Mem.head _))
theorem splitHeadFlattenCF {α:Type u} (l:List (List α)) (h:l≠[]) (hh:l.head h≠[]) (hf:l.flatten≠[]) :
    (l.head h).head hh=l.flatten.head hf := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>cases a with | nil=>exact False.elim (hh rfl) | cons a s=>rfl
theorem splitLastConsCF {α:Type u} (a:α) (l:List α) (h:l≠[]) : (a::l).getLast (fun e=>nomatch e)=l.getLast h := by
  cases l with | nil=>exact False.elim (h rfl) | cons b l=>rfl
theorem splitLastAppendCF {α:Type u} (l r:List α) (hr:r≠[]) :
    (l++r).getLast (splitAppendNeCF l r hr)=r.getLast hr := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have hh:l++r≠[]:=splitAppendNeCF l r hr
    exact (splitLastConsCF a (l++r) hh).trans ih
theorem splitLastFlattenCF {α:Type u} (l:List (List α)) (h:l≠[]) (hn:[]∉l) (hf:l.flatten≠[]) :
    (l.getLast h).getLast (fun e=>hn (e ▸ splitLastMemCF l h))=l.flatten.getLast hf := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>
      change a.getLast _=(a++[]).getLast _
      have e:a++[]=a:=rotAppendNil a
      have eh:∀ (x y:List α),x=y→∀ hx:x≠[],∀ hy:y≠[],x.getLast hx=y.getLast hy:=by intro x y e;cases e;intro _ _;rfl
      exact eh _ _ e.symm _ _
    | cons b l=>
      have hn':[]∉b::l:=fun h=>hn (List.Mem.tail _ h)
      have hf':(b::l).flatten≠[]:=splitFlattenNeCF _ (fun h=>nomatch h) hn'
      exact (ih (fun h=>nomatch h) hn' hf').trans (splitLastAppendCF a (b::l).flatten hf').symm
theorem splitHeadPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Bool) (l:List α) (h:l≠[]) :
    ((l.splitBy r).head (splitNeNilCF r l h)).head (splitNestedHeadNECF r l h)=l.head h := by
  have e:=splitFlattenPA shift zero r l
  have eh:∀ (x y:List α),x=y→∀ hx:x≠[],∀ hy:y≠[],x.head hx=y.head hy:=by intro x y e;cases e;intro _ _;rfl
  exact (splitHeadFlattenCF (l.splitBy r) _ _ (splitFlattenNeCF _ (splitNeNilCF r l h) (splitNoEmptyCF r l))).trans (eh _ _ e _ _)
theorem splitLastPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Bool) (l:List α) (h:l≠[]) :
    ((l.splitBy r).getLast (splitNeNilCF r l h)).getLast (splitNestedLastNECF r l h)=l.getLast h := by
  have e:=splitFlattenPA shift zero r l
  have eh:∀ (x y:List α),x=y→∀ hx:x≠[],∀ hy:y≠[],x.getLast hx=y.getLast hy:=by intro x y e;cases e;intro _ _;rfl
  exact (splitLastFlattenCF (l.splitBy r) _ (splitNoEmptyCF r l) (splitFlattenNeCF _ (splitNeNilCF r l h) (splitNoEmptyCF r l))).trans (eh _ _ e _ _)
end Peanlib.ScopeListSum
