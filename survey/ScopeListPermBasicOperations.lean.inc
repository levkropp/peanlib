namespace Peanlib.ScopeListSum
open Peanlib.ListPermRecClean
universe u v
theorem permReflexPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l:List α) : l.Perm l :=
  permSoundPA shift unshift zero outside l l ((basicConsMemPA shift unshift zero l l _).mpr (Or.inl rfl))
theorem permSymmPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) {l r:List α} (p:l.Perm r) : r.Perm l := by
  induction p with
  | nil=>exact permReflexPA shift unshift zero outside []
  | cons a p ih=>exact ih.cons a
  | swap a b l=>exact List.Perm.swap b a l
  | trans p q ih1 ih2=>exact ih2.trans ih1
theorem permFlatLeftPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (f g:α→List β) (h:∀ a∈l,(f a).Perm (g a)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    exact (h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))).append (ih (fun b hb=>h b ((basicConsMemPA shift unshift zero b a l).mpr (Or.inr hb))))
theorem permFlatRightPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (f:α→List β) {l r:List α} (p:l.Perm r) : (l.flatMap f).Perm (r.flatMap f) := by
  induction p with
  | nil=>exact List.Perm.nil
  | cons a p ih=>exact ih.append_left (f a)
  | swap a b l=>
    change (f b++(f a++l.flatMap f)).Perm (f a++(f b++l.flatMap f))
    rw [←basicAppendAssocPA shift zero,←basicAppendAssocPA shift zero]
    exact (permAppendCommCF (f b) (f a)).append_right _
  | trans p q ih1 ih2=>exact ih1.trans ih2
theorem permFlatSplitPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (l:List α) (f g:α→List β) :
    (l.flatMap fun x=>f x++g x).Perm (l.flatMap f++l.flatMap g) := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    change ((f a++g a)++l.flatMap (fun x=>f x++g x)).Perm ((f a++l.flatMap f)++(g a++l.flatMap g))
    apply ((ih.append_left (f a++g a))).trans
    rw [basicAppendAssocPA shift zero,basicAppendAssocPA shift zero]
    apply List.Perm.append_left
    rw [←basicAppendAssocPA shift zero,←basicAppendAssocPA shift zero]
    exact (permAppendCommCF (g a) (l.flatMap f)).append_right _
theorem permFlatMapAppendPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (l:List α) (f:α→β) (g:α→List β) :
    (l.map f++l.flatMap g).Perm (l.flatMap fun x=>f x::g x) := by
  have h:=(permFlatSplitPA shift zero l (fun x=>[f x]) g).symm
  rw [permFlatSingletonCF] at h
  exact h
theorem permProductRightPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) {l r:List α} (t:List β) (p:l.Perm r) :
    (l.product t).Perm (r.product t) :=
  permFlatRightPA shift zero (fun a=>t.map (fun b=>(a,b))) p
theorem permProductLeftPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) {r t:List β} (p:r.Perm t) :
    (l.product r).Perm (l.product t) :=
  permFlatLeftPA shift unshift zero l _ _ (fun a _=> permRelImpPA shift unshift zero (fun b q=>(a,b)=q) (fun _ _ _ h h'=>h.symm.trans h')
    (permRelMapPA shift unshift zero (fun b=>(a,b)) r) (permRelMapPA shift unshift zero (fun b=>(a,b)) t) p)
theorem permFoldlPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:β→α→β) (comm:∀ b x y,f (f b x) y=f (f b y) x) {l r:List α} (p:l.Perm r) :
    ∀ b,l.foldl f b=r.foldl f b := by
  induction p with
  | nil=>intro b;rfl
  | cons a p ih=>intro b;exact ih (f b a)
  | swap a b l=>
    intro z
    have h:1<([a,b]:List α).length:=(nLtIff _ _).mp (shift 1 0 (zero 0))
    have e1:([a,b]:List α).foldl f z=f (f z a) b:=basicFoldlStepPA unshift f z [a,b] 1 h
    have e2:([b,a]:List α).foldl f z=f (f z b) a:=basicFoldlStepPA unshift f z [b,a] 1 h
    change ([b,a]++l).foldl f z=([a,b]++l).foldl f z
    rw [basicFoldlAppendCF,basicFoldlAppendCF,e2,e1,comm]
  | trans p q ih1 ih2=>intro b;exact (ih1 b).trans (ih2 b)
theorem permFoldrPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (f:α→β→β)
    (comm:∀ x y b,f x (f y b)=f y (f x b)) {l r:List α} (p:l.Perm r) (b:β) : l.foldr f b=r.foldr f b := by
  have pr:l.reverse.Perm r.reverse:=(permReverseCF l).trans (p.trans (permReverseCF r).symm)
  exact (basicReverseFoldlPA shift zero strict f b l).symm.trans ((permFoldlPA shift unshift zero (fun b x=>f x b) (fun b x y=>comm y x b) pr b).trans (basicReverseFoldlPA shift zero strict f b r))
end Peanlib.ScopeListSum
