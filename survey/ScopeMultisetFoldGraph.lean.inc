namespace Peanlib.ScopeListSum
universe u v
def multiFoldlCF {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:β→α→β) (comm:∀ b x y,f (f b x) y=f (f b y) x) (b:β) (s:Multiset α) : β :=
  Quot.liftOn s (fun l:List α=>l.foldl f b) (fun _ _ p=>permFoldlPA shift unshift zero f comm p b)
def multiFoldrCF {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (f:α→β→β) (comm:∀ x y b,f x (f y b)=f y (f x b)) (b:β) (s:Multiset α) : β :=
  Quot.liftOn s (fun l:List α=>l.foldr f b) (fun _ _ p=>permFoldrPA shift unshift zero strict f comm p b)
theorem multiFoldrSwapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:α→β→β) (comm:∀ x y b,f x (f y b)=f y (f x b)) (b:β) (s:Multiset α) :
    multiFoldrCF shift unshift zero strict f comm b s=multiFoldlCF shift unshift zero (fun x y=>f y x) (fun b x y=>comm y x b) b s := by
  refine Quot.inductionOn s ?_
  intro l
  exact (foldDualFlipLeftPA shift unshift zero strict comp f comm l b).symm
theorem multiFoldlSwapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (f:β→α→β) (comm:∀ b x y,f (f b x) y=f (f b y) x) (b:β) (s:Multiset α) :
    multiFoldlCF shift unshift zero f comm b s=multiFoldrCF shift unshift zero strict (fun x y=>f y x) (fun x y b=>comm b y x) b s := by
  refine Quot.inductionOn s ?_
  intro l
  exact (foldDualFlipRightPA shift unshift zero f comm l b).symm
end Peanlib.ScopeListSum
