namespace Peanlib.ScopeListSum
universe u v
theorem foldDualReversePA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (l:List α) :
    l.foldl (flip List.cons) []=l.reverse := by
  have e:=congrArg List.reverse (basicReverseFoldConsPA shift zero comp l)
  rw [basicReverseInvPA shift zero comp] at e
  exact e
theorem foldDualLeftConsPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:β→α→β)
    (hf:∀ b x y,f (f b x) y=f (f b y) x) (l:List α) (a:α) (b:β) :
    (a::l).foldl f b=f (l.foldl f b) a := by
  have p:(a::l).Perm (l++[a]):=permAppendCommCF [a] l
  exact (permFoldlPA shift unshift zero f hf p b).trans (basicFoldlConcatPA unshift f b a l)
theorem foldDualRightConsPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:α→β→β)
    (hf:∀ x y b,f x (f y b)=f y (f x b)) (l:List α) (a:α) (b:β) :
    (a::l).foldr f b=l.foldr f (f a b) := by
  have p:(a::l).Perm (l++[a]):=permAppendCommCF [a] l
  exact (permFoldrPA shift unshift zero strict f hf p b).trans (basicFoldrConcatPA shift zero strict comp f b a l)
theorem foldDualHeadStepPA {α:Type u} {β:Type v} (unshift:VecUnshift) (zero:VecZero) (f:β→α→β) (a:α) (b:β) (l:List α) :
    (a::l).foldl f b=l.foldl f (f b a) := by
  have h:0<([a]:List α).length:=(nLtIff _ _).mp (zero 0)
  have e:([a]:List α).foldl f b=f b a:=basicFoldlStepPA unshift f b [a] 0 h
  exact (basicFoldlAppendCF f b [a] l).trans (congrArg (List.foldl f · l) e)
theorem foldDualAssoc1PA {α:Type u} (unshift:VecUnshift) (zero:VecZero) (f:α→α→α)
    (assoc:∀ a b c,f (f a b) c=f a (f b c)) (l:List α) (a b:α) :
    f (l.foldl f a) b=f a (l.foldr f b) := by
  induction l generalizing a with
  | nil=>rfl
  | cons x l ih=>
    rw [foldDualHeadStepPA unshift zero]
    exact (ih (f a x)).trans (assoc a x (l.foldr f b))
theorem foldDualAssocLeftPA {α:Type u} (unshift:VecUnshift) (zero:VecZero) (f:α→α→α)
    (assoc:∀ a b c,f (f a b) c=f a (f b c)) (l:List α) (a b:α) :
    l.foldl f (f a b)=f a (l.foldl f b) := by
  induction l generalizing b with
  | nil=>rfl
  | cons x l ih=>
    rw [foldDualHeadStepPA unshift zero,foldDualHeadStepPA unshift zero,assoc]
    exact ih (f b x)
theorem foldDualCommutePA {α:Type u} (unshift:VecUnshift) (zero:VecZero) (f:α→α→α)
    (assoc:∀ a b c,f (f a b) c=f a (f b c)) (l:List α) (a:α) (ha:∀ x,f a x=f x a) :
    l.foldl f a=l.foldr f a := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    rw [foldDualHeadStepPA unshift zero,ha,foldDualAssocLeftPA unshift zero f assoc,ih]
    rfl
theorem foldDualFlipLeftPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement)
    (f:α→β→β) (comm:∀ x y b,f x (f y b)=f y (f x b)) (l:List α) (b:β) :
    l.foldl (flip f) b=l.foldr f b := by
  induction l generalizing b with
  | nil=>rfl
  | cons a l ih=>
    rw [foldDualHeadStepPA unshift zero,foldDualRightConsPA shift unshift zero strict comp f comm]
    exact ih (f a b)
theorem foldDualFlipRightPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:β→α→β)
    (comm:∀ b x y,f (f b x) y=f (f b y) x) (l:List α) (b:β) :
    l.foldr (flip f) b=l.foldl f b := by
  induction l generalizing b with
  | nil=>rfl
  | cons a l ih=>
    change f (l.foldr (flip f) b) a = (a::l).foldl f b
    rw [ih,foldDualLeftConsPA shift unshift zero f comm]
end Peanlib.ScopeListSum
