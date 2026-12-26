namespace Peanlib.ScopeListSum
universe u v w z
theorem rotAccumTwoIgnoreLeft {α:Type u} {β:Type v} {γ:Type w} {σ:Type z}
    (l:List α) (r:List β) (f:α→β→σ→σ×γ) (g:β→σ→σ×γ) (s:σ) (he:l.length=r.length) (h:∀ a b s,f a b s=g b s) :
    List.mapAccumr₂ f l r s=List.mapAccumr g r s := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr,List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he),h]
theorem rotAccumTwoIgnoreRight {α:Type u} {β:Type v} {γ:Type w} {σ:Type z}
    (l:List α) (r:List β) (f:α→β→σ→σ×γ) (g:α→σ→σ×γ) (s:σ) (he:l.length=r.length) (h:∀ a b s,f a b s=g a s) :
    List.mapAccumr₂ f l r s=List.mapAccumr g l s := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr,List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he),h]
theorem vecAccumTwoIgnoreLeft {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (len:VecLenUnique) (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→σ→σ×γ) (g:β→σ→σ×γ) (s:σ) (h:∀ a b s,f a b s=g b s) :
    vecAccumTwo f xs ys s=vecAccum g ys s := by
  have e:=rotAccumTwoIgnoreLeft xs.val ys.val f g s ((vecLenValue len xs).trans (vecLenValue len ys).symm) h
  have h1:=congrArg Prod.fst e
  have h2:=congrArg Prod.snd e
  exact vecAccumProdExt outside _ _ h1 h2
theorem vecAccumTwoIgnoreRight {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (len:VecLenUnique) (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→σ→σ×γ) (g:α→σ→σ×γ) (s:σ) (h:∀ a b s,f a b s=g a s) :
    vecAccumTwo f xs ys s=vecAccum g xs s := by
  have e:=rotAccumTwoIgnoreRight xs.val ys.val f g s ((vecLenValue len xs).trans (vecLenValue len ys).symm) h
  have h1:=congrArg Prod.fst e
  have h2:=congrArg Prod.snd e
  exact vecAccumProdExt outside _ _ h1 h2
theorem rotAccumTwoSwap {α:Type u} {β:Type v} {γ:Type w} {σ:Type z}
    (l:List α) (r:List β) (f:α→β→σ→σ×γ) (g:β→α→σ→σ×γ) (s:σ) (h:∀ a b s,f a b s=g b a s) :
    List.mapAccumr₂ f l r s=List.mapAccumr₂ g r l s := by
  induction l generalizing r with
  | nil=>cases r <;> rfl
  | cons a l ih=>cases r with
    | nil=>rfl
    | cons b r=>
      simp only [List.mapAccumr₂]
      rw [ih r,h]
theorem vecAccumTwoSwap {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→σ→σ×γ) (g:β→α→σ→σ×γ) (s:σ) (h:∀ a b s,f a b s=g b a s) :
    vecAccumTwo f xs ys s=vecAccumTwo g ys xs s := by
  have e:=rotAccumTwoSwap xs.val ys.val f g s h
  have h1:=congrArg Prod.fst e
  have h2:=congrArg Prod.snd e
  exact vecAccumProdExt outside _ _ h1 h2
theorem vecMapTwoSwap {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (len:VecLenUnique) (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→γ) (g:β→α→γ) (h:∀ a b,f a b=g b a) :
    vecMapTwo f xs ys=vecMapTwo g ys xs := by
  apply vecExt outside;intro i
  rw [vecMapTwoGet len,vecMapTwoGet len]
  exact h _ _
end Peanlib.ScopeListSum
