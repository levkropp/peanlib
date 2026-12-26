namespace Peanlib.ScopeListSum
universe u v w z h
theorem rotAccumBisim {α:Type u} {β:Type v} {σ₁:Type w} {σ₂:Type z}
    (l:List α) (f₁:α→σ₁→σ₁×β) (f₂:α→σ₂→σ₂×β) (s₁:σ₁) (s₂:σ₂) (R:σ₁→σ₂→Prop) (h0:R s₁ s₂)
    (hR:∀ {s t} a,R s t→R (f₁ a s).1 (f₂ a t).1 ∧ (f₁ a s).2=(f₂ a t).2) :
    R (List.mapAccumr f₁ l s₁).1 (List.mapAccumr f₂ l s₂).1 ∧ (List.mapAccumr f₁ l s₁).2=(List.mapAccumr f₂ l s₂).2 := by
  induction l with
  | nil=>exact ⟨h0,rfl⟩
  | cons a l ih=>
    obtain ⟨hr,he⟩:=ih
    obtain ⟨hr',he'⟩:=hR a hr
    exact ⟨hr',congrArg₂ List.cons he' he⟩
theorem rotAccumTwoBisim {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h}
    (l:List α) (r:List β) (f₁:α→β→σ₁→σ₁×γ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂)
    (R:σ₁→σ₂→Prop) (h0:R s₁ s₂) (hR:∀ {s t} a b,R s t→R (f₁ a b s).1 (f₂ a b t).1 ∧ (f₁ a b s).2=(f₂ a b t).2) :
    R (List.mapAccumr₂ f₁ l r s₁).1 (List.mapAccumr₂ f₂ l r s₂).1 ∧ (List.mapAccumr₂ f₁ l r s₁).2=(List.mapAccumr₂ f₂ l r s₂).2 := by
  induction l generalizing r with
  | nil=>exact ⟨h0,rfl⟩
  | cons a l ih=>cases r with
    | nil=>exact ⟨h0,rfl⟩
    | cons b r=>
      obtain ⟨hr,he⟩:=ih r
      obtain ⟨hr',he'⟩:=hR a b hr
      exact ⟨hr',congrArg₂ List.cons he' he⟩
theorem vecAccumBisim {α:Type u} {β:Type v} {σ₁:Type w} {σ₂:Type z} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (f₁:α→σ₁→σ₁×β) (f₂:α→σ₂→σ₂×β) (s₁:σ₁) (s₂:σ₂) (R:σ₁→σ₂→Prop) (h0:R s₁ s₂)
    (hR:∀ {s t} a,R s t→R (f₁ a s).1 (f₂ a t).1 ∧ (f₁ a s).2=(f₂ a t).2) :
    R (vecAccum f₁ xs s₁).1 (vecAccum f₂ xs s₂).1 ∧ (vecAccum f₁ xs s₁).2=(vecAccum f₂ xs s₂).2 :=
  let p:=rotAccumBisim xs.val f₁ f₂ s₁ s₂ R h0 hR
  ⟨p.1,vecToListInjective outside _ _ p.2⟩
theorem vecAccumTwoBisim {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f₁:α→β→σ₁→σ₁×γ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂)
    (R:σ₁→σ₂→Prop) (h0:R s₁ s₂) (hR:∀ {s t} a b,R s t→R (f₁ a b s).1 (f₂ a b t).1 ∧ (f₁ a b s).2=(f₂ a b t).2) :
    R (vecAccumTwo f₁ xs ys s₁).1 (vecAccumTwo f₂ xs ys s₂).1 ∧ (vecAccumTwo f₁ xs ys s₁).2=(vecAccumTwo f₂ xs ys s₂).2 :=
  let p:=rotAccumTwoBisim xs.val ys.val f₁ f₂ s₁ s₂ R h0 hR
  ⟨p.1,vecToListInjective outside _ _ p.2⟩
theorem rotMapAccumUnit {α:Type u} {β:Type v} (f:α→β) (l:List α) :
    l.map f=(List.mapAccumr (fun x (_:Unit)=>((),f x)) l ()).2 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (f a)) ih
theorem rotMapTwoAccumUnit {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) :
    List.zipWith f l r=(List.mapAccumr₂ (fun x y (_:Unit)=>((),f x y)) l r ()).2 := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>cases r with
    | nil=>rfl
    | cons b r=>exact congrArg (List.cons (f a b)) (ih r)
theorem vecMapAccumUnit {α:Type u} {β:Type v} {n:Nat} (outside:VecOutside) (f:α→β) (xs:Vect α n) :
    vecMap f xs=(vecAccum (fun x (_:Unit)=>((),f x)) xs ()).2 :=
  vecToListInjective outside _ _ (rotMapAccumUnit f xs.val)
theorem vecMapTwoAccumUnit {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (outside:VecOutside) (f:α→β→γ) (xs:Vect α n) (ys:Vect β n) :
    vecMapTwo f xs ys=(vecAccumTwo (fun x y (_:Unit)=>((),f x y)) xs ys ()).2 :=
  vecToListInjective outside _ _ (rotMapTwoAccumUnit f xs.val ys.val)
theorem vecAccumStateMap {α:Type u} {β:Type v} {σ:Type w} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (f:α→σ→σ×β) (s₀:σ) (S:σ→Prop) (h₀:S s₀)
    (closure:∀ a s,S s→S (f a s).1) (out:∀ a s t,S s→S t→(f a s).2=(f a t).2) :
    (vecAccum f xs s₀).2=vecMap (fun x=>(f x s₀).2) xs := by
  have H:=vecAccumBisim outside xs f (fun x (_:Unit)=>((),(f x s₀).2)) s₀ () (fun s _=>S s) h₀ (fun {s} {_} a hs=>⟨closure a s hs,out a s s₀ hs h₀⟩)
  exact H.2.trans (vecMapAccumUnit outside _ _).symm
theorem vecAccumTwoStateMap {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→σ→σ×γ) (s₀:σ) (S:σ→Prop) (h₀:S s₀)
    (closure:∀ a b s,S s→S (f a b s).1) (out:∀ a b s t,S s→S t→(f a b s).2=(f a b t).2) :
    (vecAccumTwo f xs ys s₀).2=vecMapTwo (fun x y=>(f x y s₀).2) xs ys := by
  have H:=vecAccumTwoBisim outside xs ys f (fun x y (_:Unit)=>((),(f x y s₀).2)) s₀ () (fun s _=>S s) h₀ (fun {s} {_} a b hs=>⟨closure a b s hs,out a b s s₀ hs h₀⟩)
  exact H.2.trans (vecMapTwoAccumUnit outside _ _ _).symm
theorem vecAccumConst {α:Type u} {β:Type v} {σ:Type w} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (f:α→σ→σ×β) (s:σ) (h:∀ a,(f a s).1=s) :
    vecAccum f xs s=(s,vecMap (fun x=>(f x s).2) xs) := by
  have H:=vecAccumBisim outside xs f (fun x (_:Unit)=>((),(f x s).2)) s () (fun t _=>t=s) rfl
    (fun {t} {_} a ht=>by cases ht;exact ⟨h a,rfl⟩)
  have h₂:=H.2.trans (vecMapAccumUnit outside _ _).symm
  exact Prod.ext H.1 h₂
theorem vecAccumTwoConst {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→σ→σ×γ) (s:σ) (h:∀ a b,(f a b s).1=s) :
    vecAccumTwo f xs ys s=(s,vecMapTwo (fun x y=>(f x y s).2) xs ys) := by
  have H:=vecAccumTwoBisim outside xs ys f (fun x y (_:Unit)=>((),(f x y s).2)) s () (fun t _=>t=s) rfl
    (fun {t} {_} a b ht=>by cases ht;exact ⟨h a b,rfl⟩)
  have h₂:=H.2.trans (vecMapTwoAccumUnit outside _ _ _).symm
  exact Prod.ext H.1 h₂
theorem vecAccumUnused {α:Type u} {β:Type v} {σ:Type w} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (f:α→σ→σ×β) (g:α→β) (s:σ) (h:∀ a s,(f a s).2=g a) :
    (vecAccum f xs s).2=vecMap g xs :=
  (vecAccumBisim outside xs f (fun x (_:Unit)=>((),g x)) s () (fun _ _=>True) True.intro
    (fun a _=>⟨True.intro,h a _⟩)).2.trans (vecMapAccumUnit outside g xs).symm
theorem vecAccumTwoUnused {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→σ→σ×γ) (g:α→β→γ) (s:σ) (h:∀ a b s,(f a b s).2=g a b) :
    (vecAccumTwo f xs ys s).2=vecMapTwo (fun x y=>(f x y s).2) xs ys :=
  vecAccumTwoStateMap outside xs ys f s (fun _=>True) True.intro (fun _ _ _ _=>True.intro)
    (fun a b s t _ _=>(h a b s).trans (h a b t).symm)
theorem vecAccumRedPair {α:Type u} {β:Type v} {σ:Type w} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (f:α→(σ×σ)→(σ×σ)×β) (s:σ) (h:∀ x s,(f x (s,s)).1.1=(f x (s,s)).1.2) :
    (vecAccum f xs (s,s)).2=(vecAccum (fun x t=>((f x (t,t)).1.1,(f x (t,t)).2)) xs s).2 := by
  exact (vecAccumBisim outside xs f _ (s,s) s (fun q t=>q=(t,t)) rfl
    (fun {q t} a hq=>by cases hq;exact ⟨Prod.ext rfl (h a t).symm,rfl⟩)).2
theorem vecAccumTwoRedPair {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→(σ×σ)→(σ×σ)×γ) (s:σ) (h:∀ x y s,(f x y (s,s)).1.1=(f x y (s,s)).1.2) :
    (vecAccumTwo f xs ys (s,s)).2=(vecAccumTwo (fun x y t=>((f x y (t,t)).1.1,(f x y (t,t)).2)) xs ys s).2 := by
  exact (vecAccumTwoBisim outside xs ys f _ (s,s) s (fun q t=>q=(t,t)) rfl
    (fun {q t} a b hq=>by cases hq;exact ⟨Prod.ext rfl (h a b t).symm,rfl⟩)).2
end Peanlib.ScopeListSum
