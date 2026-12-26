namespace Peanlib.ScopeListSum
universe u
theorem splitLoopAccPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Bool) (l:List α) (a:α) (g:List α) (gs:List (List α)) :
    List.splitBy.loop r l a g gs=gs.reverse++List.splitBy.loop r l a g [] := by
  induction l generalizing a g gs with
  | nil=>
    change ((a::g).reverse::gs).reverse=gs.reverse++[(a::g).reverse]
    exact rotReverseCons _ _
  | cons b l ih=>
    change (match r a b with | true=>List.splitBy.loop r l b (a::g) gs | false=>List.splitBy.loop r l b [] ((a::g).reverse::gs)) =
       gs.reverse++(match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse])
    cases e:r a b
    case true=>exact ih b (a::g) gs
    case false=>
      rw [ih b [] ((a::g).reverse::gs),ih b [] [(a::g).reverse],rotReverseCons]
      exact basicAppendAssocPA shift zero gs.reverse [(a::g).reverse] _
theorem splitLoopFlattenPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Bool) (l:List α) (a:α) (g:List α) :
    (List.splitBy.loop r l a g []).flatten=g.reverse++a::l := by
  induction l generalizing a g with
  | nil=>
    change (a::g).reverse++[]=g.reverse++[a]
    rw [rotAppendNil,rotReverseCons]
  | cons b l ih=>
    change (match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse]).flatten=g.reverse++a::b::l
    cases e:r a b
    case true=>
      rw [ih b (a::g),rotReverseCons]
      exact basicAppendAssocPA shift zero g.reverse [a] (b::l)
    case false=>
      rw [splitLoopAccPA shift zero r l b [] [(a::g).reverse]]
      change (a::g).reverse++(List.splitBy.loop r l b [] []).flatten=g.reverse++a::b::l
      rw [ih b [],rotReverseCons]
      exact basicAppendAssocPA shift zero g.reverse [a] (b::l)
theorem splitFlattenPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Bool) (l:List α) :
    (l.splitBy r).flatten=l := by cases l with | nil=>rfl | cons a l=>exact splitLoopFlattenPA shift zero r l a []
theorem splitEqNilPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Bool) (l:List α) :
    l.splitBy r=[]↔l=[] := by
  constructor
  · intro h;exact (splitFlattenPA shift zero r l).symm.trans (congrArg List.flatten h)
  · intro h;subst l;rfl
theorem splitNeNilPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Bool) (l:List α) :
    l.splitBy r≠[]↔l≠[] := ⟨fun h e=>h ((splitEqNilPA shift zero r l).mpr e),fun h e=>h ((splitEqNilPA shift zero r l).mp e)⟩
theorem splitRevConsNonemptyCF {α:Type u} (a:α) (g:List α) : (a::g).reverse≠[] := by
  intro h
  have e:=(rotRevLen (a::g)).symm.trans (congrArg List.length h)
  nomatch e
theorem splitLoopNoEmptyPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Bool) (l:List α) (a:α) (g:List α) :
    []∉List.splitBy.loop r l a g [] := by
  induction l generalizing a g with
  | nil=>
    change []∉[(a::g).reverse]
    intro h
    exact splitRevConsNonemptyCF a g ((basicSingletonMemPA shift unshift zero [] _).mp h).symm
  | cons b l ih=>
    change []∉(match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse])
    cases e:r a b
    case true=>exact ih b (a::g)
    case false=>
      rw [splitLoopAccPA shift zero r l b [] [(a::g).reverse]]
      intro h
      cases (basicConsMemPA shift unshift zero [] _ _).mp h with
      | inl eq=>exact splitRevConsNonemptyCF a g eq.symm
      | inr hm=>exact ih b [] hm
theorem splitNoEmptyPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Bool) (l:List α) :
    []∉l.splitBy r := by cases l with | nil=>intro h;nomatch h | cons a l=>exact splitLoopNoEmptyPA shift unshift zero r l a []
theorem splitChunkNonemptyPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Bool) (l m:List α) (h:m∈l.splitBy r) : m≠[] :=
  fun e=>splitNoEmptyPA shift unshift zero r l (e ▸ h)
end Peanlib.ScopeListSum
