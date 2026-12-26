namespace Peanlib.ScopeListSum
universe u v
theorem flattenSubAppendCF {α:Type u} {l t r s:List α} (p:l.Sublist r) (q:t.Sublist s) : (l++t).Sublist (r++s) := by
  induction p with
  | slnil=>exact q
  | cons a p ih=>exact List.Sublist.cons a ih
  | cons_cons a p ih=>exact List.Sublist.cons_cons a ih
theorem flattenSubCF {α:Type u} {l r:List (List α)} (h:l.Sublist r) : l.flatten.Sublist r.flatten := by
  induction h with
  | slnil=>exact List.Sublist.slnil
  | cons a h ih=>exact flattenSubAppendCF (basicNilSubCF a) ih
  | cons_cons a h ih=>exact flattenSubAppendCF (List.Sublist.refl a) ih
theorem flattenSubPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l r:List (List α)} (h:l.Sublist r) : l.flatten.Sublist r.flatten :=
  basicEmbedToSubPA shift unshift zero _ _ (basicSubToEmbedPA shift unshift zero (flattenSubCF h))
theorem flattenMapCF {α:Type u} {β:Type v} (f:α→List β) (l:List α) : (l.map f).flatten=l.flatMap f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (fun t=>f a++t) ih
theorem flattenSubMapCF {α:Type u} {β:Type v} (f:α→β) {l r:List α} (h:l.Sublist r) : (l.map f).Sublist (r.map f) := by
  induction h with
  | slnil=>exact List.Sublist.slnil
  | cons a h ih=>exact List.Sublist.cons (f a) ih
  | cons_cons a h ih=>exact List.Sublist.cons_cons (f a) ih
theorem flattenFlatMapSubPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→List β) {l r:List α} (h:l.Sublist r) :
    (l.flatMap f).Sublist (r.flatMap f) := by
  have e:=flattenSubPA shift unshift zero (flattenSubMapCF f h)
  rw [flattenMapCF,flattenMapCF] at e
  exact e
theorem flattenFlatMapRightPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (f g:α→List β)
    (h:∀ a∈l,(f a).Sublist (g a)) : (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil=>exact List.Sublist.slnil
  | cons a l ih=>
    exact flattenSubAppendCF (h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))) (ih (fun b hb=>h b ((basicConsMemPA shift unshift zero b a l).mpr (Or.inr hb))))
theorem flattenDropTakePA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Nat) (h:i<l.length) : (l.take (i+1)).drop i=[l.get ⟨i,h⟩] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem flattenAppendMapPA {α:Type u} (shift:VecShift) (zero:VecZero) (L:List (List α)) (x:List α) :
    x++(L.map (fun y=>y++x)).flatten=(L.map (fun y=>x++y)).flatten++x := by
  induction L with
  | nil=>exact basicAppendNilRightPA shift zero x
  | cons a L ih=>
    change x++((a++x)++(L.map (fun y=>y++x)).flatten)=((x++a)++(L.map (fun y=>x++y)).flatten)++x
    calc
      x++((a++x)++(L.map (fun y=>y++x)).flatten) = (x++a)++(x++(L.map (fun y=>y++x)).flatten) := by
        rw [basicAppendAssocPA shift zero a x,←basicAppendAssocPA shift zero x a]
      _ = (x++a)++((L.map (fun y=>x++y)).flatten++x) := congrArg (List.append (x++a)) ih
      _ = ((x++a)++(L.map (fun y=>x++y)).flatten)++x := (basicAppendAssocPA shift zero _ _ _).symm
theorem flattenOuterNeCF {α:Type u} (l:List (List α)) (h:l.flatten≠[]) : l≠[] :=
  fun eq=>h (congrArg List.flatten eq)
theorem flattenHeadNECF {α:Type u} (l:List (List α)) (hl:l≠[]) (h:(l.head hl)≠[]) : l.flatten≠[] := by
  cases l with
  | nil=>exact False.elim (hl rfl)
  | cons a l=>exact splitAppendLeftNeCF a l.flatten h
theorem flattenLastNECF {α:Type u} (l:List (List α)) (hl:l≠[]) (h:(l.getLast hl)≠[]) : l.flatten≠[] := by
  induction l with
  | nil=>exact False.elim (hl rfl)
  | cons a l ih=>
    cases l with
    | nil=>exact splitAppendLeftNeCF a [] h
    | cons b l=>exact splitAppendNeCF a (b::l).flatten (ih (fun e=>nomatch e) h)
theorem flattenHeadPA {α:Type u} (_shift:VecShift) (_unshift:VecUnshift) (zero:VecZero) (l:List (List α)) (hl:l≠[]) (h:(l.head hl)≠[]) :
    (l.head hl).head h=l.flatten.head (flattenHeadNECF l hl h) := by
  cases l with
  | nil=>exact False.elim (hl rfl)
  | cons a l=>
    cases a with
    | nil=>exact False.elim (h rfl)
    | cons b a=>
      have he:(b::a++l.flatten).head (flattenHeadNECF ((b::a)::l) hl h)=(b::a++l.flatten).get ⟨0,(nLtIff _ _).mp (zero _)⟩:=basicHeadReadPA zero _ _
      exact he.symm
theorem flattenLastPA {α:Type u} (shift:VecShift) (_unshift:VecUnshift) (zero:VecZero) (l:List (List α)) (hl:l≠[]) (h:(l.getLast hl)≠[]) :
    (l.getLast hl).getLast h=l.flatten.getLast (flattenLastNECF l hl h) := by
  induction l with
  | nil=>exact False.elim (hl rfl)
  | cons a l ih=>
    cases l with
    | nil=>
      change a.getLast h=(a++[]).getLast _
      have e:a=a++[]:=(basicAppendNilRightPA shift zero a).symm
      have eh:∀ (x y:List α),x=y→∀ hx:x≠[],∀ hy:y≠[],x.getLast hx=y.getLast hy:=by intro x y e;cases e;intro _ _;rfl
      exact eh _ _ e _ _
    | cons b l=>
      exact (ih (fun e=>nomatch e) h).trans (splitLastAppendCF a (b::l).flatten (flattenLastNECF (b::l) (fun e=>nomatch e) h)).symm
end Peanlib.ScopeListSum
