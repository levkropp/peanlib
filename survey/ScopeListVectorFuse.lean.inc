namespace Peanlib.ScopeListSum
universe u v w z h j
theorem rotAccumFuseUnary {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} (l:List α) (f₁:β→σ₁→σ₁×γ) (f₂:α→σ₂→σ₂×β) (s₁:σ₁) (s₂:σ₂) :
    List.mapAccumr (fun x s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) l (s₁,s₂)
    = let r₂:=List.mapAccumr f₂ l s₂;let r₁:=List.mapAccumr f₁ r₂.2 s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    simp only [List.mapAccumr]
    rw [ih]
theorem vecAccumFuseUnary {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {n:Nat} (outside:VecOutside) (xs:Vect α n) (f₁:β→σ₁→σ₁×γ) (f₂:α→σ₂→σ₂×β) (s₁:σ₁) (s₂:σ₂) :
    vecAccum f₁ (vecAccum f₂ xs s₂).2 s₁
    = let m:=vecAccum (fun x s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseUnary xs.val f₁ f₂ s₁ s₂
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2
theorem rotAccumBeforeMap {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} (l:List α) (f₁:β→σ→σ×γ) (f₂:α→β) (s:σ) :
    List.mapAccumr f₁ (l.map f₂) s=List.mapAccumr (fun x t=>f₁ (f₂ x) t) l s := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    simp only [List.map_cons,List.mapAccumr]
    rw [ih]
theorem vecAccumBeforeMap {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside) (xs:Vect α n) (f₁:β→σ→σ×γ) (f₂:α→β) (s:σ) :
    vecAccum f₁ (vecMap f₂ xs) s=vecAccum (fun x t=>f₁ (f₂ x) t) xs s := by
  have h:=rotAccumBeforeMap xs.val f₁ f₂ s
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  exact vecAccumProdExt outside _ _ h1 h2
theorem rotMapAfterAccum {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} (l:List α) (f₁:β→γ) (f₂:α→σ→σ×β) (s:σ) :
    (List.mapAccumr (fun x t=>let r:=f₂ x t;(r.1,f₁ r.2)) l s)=let r:=List.mapAccumr f₂ l s;(r.1,r.2.map f₁) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    simp only [List.mapAccumr,List.map_cons]
    rw [ih]
theorem vecMapAfterAccum {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside) (xs:Vect α n) (f₁:β→γ) (f₂:α→σ→σ×β) (s:σ) :
    vecMap f₁ (vecAccum f₂ xs s).2=(vecAccum (fun x t=>let r:=f₂ x t;(r.1,f₁ r.2)) xs s).2 :=
  vecToListInjective outside _ _ (congrArg Prod.snd (rotMapAfterAccum xs.val f₁ f₂ s).symm)

theorem rotAccumFuseLeft {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 y s.1;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr f₂ l s₂;let r₁:=List.mapAccumr₂ f₁ r₂.2 r s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr,List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseLeft {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ (vecAccum f₂ xs s₂).2 ys s₁=let m:=vecAccumTwo (fun x y s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 y s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseLeft xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseRight {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y s=>let r₂:=f₂ y s.2;let r₁:=f₁ x r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr f₂ r s₂;let r₁:=List.mapAccumr₂ f₁ l r₂.2 s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr,List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseRight {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ xs (vecAccum f₂ ys s₂).2 s₁=let m:=vecAccumTwo (fun x y s=>let r₂:=f₂ y s.2;let r₁:=f₁ x r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseRight xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseInnerTwo {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y s=>let r₂:=f₂ x y s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr₂ f₂ l r s₂;let r₁:=List.mapAccumr f₁ r₂.2 s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr,List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseInnerTwo {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccum f₁ (vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=vecAccumTwo (fun x y s=>let r₂:=f₂ x y s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseInnerTwo xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseTwoLL {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:γ→α→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 x s₁;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr₂ f₂ l r s₂;let r₁:=List.mapAccumr₂ f₁ r₂.2 l s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseTwoLL {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:γ→α→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ (vecAccumTwo f₂ xs ys s₂).2 xs s₁=let m:=vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 x s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseTwoLL xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseTwoLR {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 y s₁;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr₂ f₂ l r s₂;let r₁:=List.mapAccumr₂ f₁ r₂.2 r s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseTwoLR {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ (vecAccumTwo f₂ xs ys s₂).2 ys s₁=let m:=vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 y s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseTwoLR xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseTwoRL {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ x r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr₂ f₂ l r s₂;let r₁:=List.mapAccumr₂ f₁ l r₂.2 s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseTwoRL {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ xs (vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ x r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseTwoRL xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseTwoRR {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:β→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ y r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr₂ f₂ l r s₂;let r₁:=List.mapAccumr₂ f₁ r r₂.2 s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseTwoRR {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:β→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ ys (vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ y r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseTwoRR xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2
end Peanlib.ScopeListSum
