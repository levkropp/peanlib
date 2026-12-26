namespace Peanlib.ScopeListSum
universe u v
theorem permAuxFirstEqCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f g:List α→β) : (List.permutationsAux2 t ts r ys f).1=(List.permutationsAux2 t ts r ys g).1 := by
  induction ys generalizing f g with
  | nil=>rfl
  | cons a ys ih=>exact congrArg (List.cons a) (ih _ _)
theorem permAuxMapCongrCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f g:List α→β) (h:∀ x,f x=g x) : (List.permutationsAux2 t ts r ys f).2=(List.permutationsAux2 t ts r ys g).2 := by
  induction ys generalizing f g with
  | nil=>rfl
  | cons a ys ih=>
    have e1:(List.permutationsAux2 t ts r ys (fun x=>f (a::x))).1=(List.permutationsAux2 t ts r ys (fun x=>g (a::x))).1 := permAuxFirstEqCF t ts ys r _ _
    change f (t::a::(List.permutationsAux2 t ts r ys (fun x=>f (a::x))).1)::(List.permutationsAux2 t ts r ys (fun x=>f (a::x))).2=g (t::a::(List.permutationsAux2 t ts r ys (fun x=>g (a::x))).1)::(List.permutationsAux2 t ts r ys (fun x=>g (a::x))).2
    rw [e1,h,ih _ _ (fun x=>h (a::x))]
theorem permAuxMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys l q:List α) :
    q∈(List.permutationsAux2 t ts [] ys (fun x=>l++x)).2 ↔ ∃ l1 l2:List α,l2≠[] ∧ ys=l1++l2 ∧ q=l++l1++t::l2++ts := by
  induction ys generalizing l with
  | nil=>
    constructor
    · intro h;nomatch h
    · rintro ⟨x,y,hy,e,_⟩
      cases x with
      | nil=>exact False.elim (hy e.symm)
      | cons a x=>nomatch e
  | cons a ys ih=>
    rw [permAuxSecondConsPA shift unshift zero]
    have e : (List.permutationsAux2 t ts [] ys (fun x=>l++a::x)).2 = (List.permutationsAux2 t ts [] ys (fun x=>(l++[a])++x)).2 := by
      apply permAuxMapCongrCF
      intro x
      exact (rotAppendAssoc l [a] x).symm
    rw [e]
    apply (basicConsMemPA shift unshift zero _ _ _).trans
    constructor
    · intro h
      cases h with
      | inl h=>
        refine ⟨[],a::ys,(fun h=>nomatch h),rfl,?_⟩
        rw [rotAppendNil l];exact h.trans (rotAppendAssoc l (t::a::ys) ts).symm
      | inr h=>
        obtain ⟨x,y,hy,e,hq⟩:=(ih (l++[a])).mp h
        refine ⟨a::x,y,hy,congrArg (List.cons a) e,?_⟩
        rw [hq,rotAppendAssoc l [a] x]
        rfl
    · rintro ⟨x,y,hy,e,hq⟩
      cases x with
      | nil=>
        apply Or.inl
        rw [rotAppendNil l] at hq
        exact hq.trans ((congrArg (fun z=>l++t::z++ts) e.symm).trans (rotAppendAssoc l (t::a::ys) ts))
      | cons b x=>
        have he:a::ys=b::(x++y):=e
        have hab:a=b:=(List.cons.inj he).1
        have ht:ys=x++y:=(List.cons.inj he).2
        subst b
        apply Or.inr
        apply (ih (l++[a])).mpr
        refine ⟨x,y,hy,ht,?_⟩
        rw [hq,rotAppendAssoc l [a] x]
        rfl
theorem permAuxMemIdPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys q:List α) :
    q∈(List.permutationsAux2 t ts [] ys id).2 ↔ ∃ l1 l2:List α,l2≠[] ∧ ys=l1++l2 ∧ q=l1++t::l2++ts :=
  permAuxMemPA shift unshift zero t ts ys [] q
theorem permAuxFoldPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts:List α) (r L:List (List α)) :
    L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r=(L.flatMap fun y=>(List.permutationsAux2 t ts [] y id).2)++r := by
  induction L with
  | nil=>rfl
  | cons a L ih=>
    change (List.permutationsAux2 t ts (L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r) a id).2=((List.permutationsAux2 t ts [] a id).2++L.flatMap (fun y=>(List.permutationsAux2 t ts [] y id).2))++r
    rw [←permAuxSecondAppendPA shift unshift zero,ih,rotAppendAssoc]
theorem permFlatMemPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (f:α→List β) (l:List α) (q:β) :
    q∈l.flatMap f ↔ ∃ a,a∈l ∧ q∈f a := by
  induction l with
  | nil=>exact ⟨fun h=>(nomatch h),fun ⟨_,h,_⟩=>(nomatch h)⟩
  | cons a l ih=>
    change q∈f a++l.flatMap f↔_
    apply (basicAppendMemPA shift unshift zero outside _ _ _).trans
    constructor
    · intro h
      cases h with
      | inl h=>exact ⟨a,List.Mem.head _,h⟩
      | inr h=>obtain ⟨b,hb,hq⟩:=ih.mp h;exact ⟨b,List.Mem.tail _ hb,hq⟩
    · rintro ⟨b,hb,hq⟩
      cases (basicConsMemPA shift unshift zero b a l).mp hb with
      | inl e=>exact Or.inl (e ▸ hq)
      | inr hb=>exact Or.inr (ih.mpr ⟨b,hb,hq⟩)
theorem permAuxFoldMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (t:α) (ts:List α) (r L:List (List α)) (q:List α) :
    q∈L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r ↔ q∈r ∨ ∃ l1 l2:List α,l1++l2∈L ∧ l2≠[] ∧ q=l1++t::l2++ts := by
  rw [permAuxFoldPA shift unshift zero]
  apply (basicAppendMemPA shift unshift zero outside _ _ _).trans
  constructor
  · intro h
    cases h with
    | inr h=>exact Or.inl h
    | inl h=>
      obtain ⟨a,ha,hq⟩:=(permFlatMemPA shift unshift zero outside _ L q).mp h
      obtain ⟨x,y,hy,e,hq⟩:=(permAuxMemIdPA shift unshift zero t ts a q).mp hq
      exact Or.inr ⟨x,y,e ▸ ha,hy,hq⟩
  · intro h
    cases h with
    | inl h=>exact Or.inr h
    | inr h=>
      obtain ⟨x,y,hxy,hy,hq⟩:=h
      exact Or.inl ((permFlatMemPA shift unshift zero outside _ L q).mpr ⟨x++y,hxy,(permAuxMemIdPA shift unshift zero t ts (x++y) q).mpr ⟨x,y,hy,rfl,hq⟩⟩)
end Peanlib.ScopeListSum
