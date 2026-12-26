namespace Peanlib.ScopeListSum
universe u v w z
theorem basicTakeStepPA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Nat) (h:i<l.length) : l.take (i+1)=l.take i++[l.get ⟨i,h⟩] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i ((nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr h))))
theorem basicTakeAllCF {α:Type u} (l:List α) : l.take l.length=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem basicTakeAppendCF {α:Type u} (l t:List α) : (l++t).take l.length=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem basicFoldlAppendCF {α:Type u} {β:Type v} (f:β→α→β) (b:β) (l t:List α) : (l++t).foldl f b=t.foldl f (l.foldl f b) := by
  induction l generalizing b with | nil=>rfl | cons a l ih=>exact ih (f b a)
theorem basicFoldlStepPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β→α→β) (b:β) (l:List α) (i:Nat) (h:i<l.length) :
    (l.take (i+1)).foldl f b=f ((l.take i).foldl f b) (l.get ⟨i,h⟩) := by
  rw [basicTakeStepPA unshift l i h,basicFoldlAppendCF];rfl
theorem basicFoldlExtPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f g:β→α→β) (b:β) (l:List α) (H:∀ b:β,∀ a∈l,f b a=g b a) : l.foldl f b=l.foldl g b := by
  have h : ∀ n:Nat,n≤l.length→(l.take n).foldl f b=(l.take n).foldl g b := by
    intro n
    induction n with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift f b l i hi,basicFoldlStepPA unshift g b l i hi,ih (Nat.le_of_lt hi)]
      exact H _ _ (basicGetMemPA unshift l ⟨i,hi⟩)
  exact (congrArg (fun l=>l.foldl f b) (basicTakeAllCF l).symm).trans ((h l.length (Nat.le_refl _)).trans (congrArg (fun l=>l.foldl g b) (basicTakeAllCF l)))
theorem basicFoldlFixedPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β→α→β) (b:β) (hf:∀ a,f b a=b) (l:List α) : l.foldl f b=b := by
  have h:∀ n:Nat,n≤l.length→(l.take n).foldl f b=b := by
    intro n
    induction n with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift f b l i hi,ih (Nat.le_of_lt hi),hf]
  exact (congrArg (fun l=>l.foldl f b) (basicTakeAllCF l).symm).trans (h l.length (Nat.le_refl _))
theorem basicFoldlHomPA {ι:Type u} {α:Type v} {β:Type w} {γ:Type z} (unshift:VecUnshift) (l:List ι) (f:α→β→γ) (op₁:α→ι→α) (op₂:β→ι→β) (op₃:γ→ι→γ) (a:α) (b:β) (h:∀ a b i,f (op₁ a i) (op₂ b i)=op₃ (f a b) i) :
    l.foldl op₃ (f a b)=f (l.foldl op₁ a) (l.foldl op₂ b) := by
  have hh:∀ n:Nat,n≤l.length→(l.take n).foldl op₃ (f a b)=f ((l.take n).foldl op₁ a) ((l.take n).foldl op₂ b) := by
    intro n
    induction n with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift op₃ (f a b) l i hi,basicFoldlStepPA unshift op₁ a l i hi,basicFoldlStepPA unshift op₂ b l i hi,ih (Nat.le_of_lt hi)]
      exact (h _ _ _).symm
  have hfull:=hh l.length (Nat.le_refl _)
  rw [basicTakeAllCF] at hfull
  exact hfull
theorem basicFoldlConcatPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β→α→β) (b:β) (a:α) (l:List α) :
    (l++[a]).foldl f b=f (l.foldl f b) a := by
  have el:(l++[a]).length=l.length+1:=rotAppendLen l [a]
  have hi:l.length<(l++[a]).length:=el.symm ▸ Nat.lt_succ_self _
  have eFull:(l++[a]).take (l.length+1)=l++[a]:=el ▸ basicTakeAllCF (l++[a])
  have er:(l++[a]).get ⟨l.length,hi⟩=a:=Option.some.inj ((rotGetSome (l++[a]) l.length hi).symm.trans (rotGetAppendAt l [a] 0))
  rw [←eFull,basicFoldlStepPA unshift f b (l++[a]) l.length hi,basicTakeAppendCF,er]
theorem basicReverseFoldlPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (f:α→β→β) (b:β) (l:List α) : l.reverse.foldl (fun acc a=>f a acc) b=l.foldr f b := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [basicReverseConsPA shift zero strict,basicFoldlAppendCF,ih]
    rfl
theorem basicReverseMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (l:List α) (a:α) (h:a∈l.reverse) : a∈l := by
  obtain ⟨i,e⟩:=basicMemGetPA shift zero h
  have hi:i.val<l.length:=rotRevLen l ▸ i.isLt
  let j:=l.length-(i.val+1)
  have he:i.val+j+1=l.length:=rotCompWitness i.val l.length hi
  have hj:j<l.length:=(nLtIff _ _).mp (comp l.length i.val j he)
  exact ((basicReverseReadCF l i.val j i.isLt hj he).symm.trans e) ▸ basicGetMemPA unshift l ⟨j,hj⟩
theorem basicFoldrExtPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f g:α→β→β) (b:β) (l:List α) (H:∀ a∈l,∀ b,f a b=g a b) : l.foldr f b=l.foldr g b :=
  (basicReverseFoldlPA shift zero strict f b l).symm.trans ((basicFoldlExtPA unshift (fun b a=>f a b) (fun b a=>g a b) b l.reverse (fun b a ha=>H a (basicReverseMemPA shift unshift zero comp l a ha) b)).trans (basicReverseFoldlPA shift zero strict g b l))
theorem basicFoldrFixedPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (f:α→β→β) (b:β) (hf:∀ a,f a b=b) (l:List α) : l.foldr f b=b :=
  (basicReverseFoldlPA shift zero strict f b l).symm.trans (basicFoldlFixedPA unshift (fun b a=>f a b) b hf l.reverse)
theorem basicFoldrHomPA {ι:Type u} {α:Type v} {β:Type w} {γ:Type z} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List ι) (f:α→β→γ) (op₁:ι→α→α) (op₂:ι→β→β) (op₃:ι→γ→γ) (a:α) (b:β) (h:∀ a b i,f (op₁ i a) (op₂ i b)=op₃ i (f a b)) :
    l.foldr op₃ (f a b)=f (l.foldr op₁ a) (l.foldr op₂ b) := by
  rw [←basicReverseFoldlPA shift zero strict op₃ (f a b) l,←basicReverseFoldlPA shift zero strict op₁ a l,←basicReverseFoldlPA shift zero strict op₂ b l]
  exact basicFoldlHomPA unshift l.reverse f (fun a i=>op₁ i a) (fun b i=>op₂ i b) (fun c i=>op₃ i c) a b h
theorem basicFoldrConcatPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:α→β→β) (b:β) (a:α) (l:List α) : (l++[a]).foldr f b=l.foldr f (f a b) := by
  rw [←basicReverseFoldlPA shift zero strict f b (l++[a]),basicReverseConcatPA shift zero strict comp]
  exact basicReverseFoldlPA shift zero strict f (f a b) l
theorem basicFoldConsReverseCF {α:Type u} (l t:List α) : l.foldl (fun acc a=>a::acc) t=l.reverseAux t := by
  induction l generalizing t with | nil=>rfl | cons a l ih=>exact ih (a::t)
theorem basicReverseFoldConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (l:List α) : (l.foldl (fun acc a=>a::acc) []).reverse=l := by
  rw [basicFoldConsReverseCF];exact basicReverseInvPA shift zero comp l
theorem basicFoldInjPA {α:Type u} (unshift:VecUnshift) (l:List (α→α)) (f:α→α) (h:∀ g∈l,Function.Injective g) (hf:Function.Injective f) : Function.Injective (l.foldl Function.comp f) := by
  have hh:∀ n:Nat,n≤l.length→Function.Injective ((l.take n).foldl Function.comp f) := by
    intro n
    induction n with
    | zero=>intro _;exact hf
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift Function.comp f l i hi]
      intro x y e
      exact h _ (basicGetMemPA unshift l ⟨i,hi⟩) (ih (Nat.le_of_lt hi) e)
  have hs:=hh l.length (Nat.le_refl _)
  rw [basicTakeAllCF] at hs
  exact hs
theorem basicFoldlMFromCF {α:Type u} {β:Type v} {m:Type v→Type w} [Monad m] [LawfulMonad m] (f:β→α→m β) (l:List α) (mb:m β) :
    (mb >>= fun b=>l.foldlM f b)=l.foldl (fun mb a=>mb >>= fun b=>f b a) mb := by
  induction l generalizing mb with
  | nil=>exact bind_pure mb
  | cons a l ih=>
    change (mb >>= fun b=>f b a >>= fun b'=>l.foldlM f b')=l.foldl (fun mb a=>mb >>= fun b=>f b a) (mb >>= fun b=>f b a)
    exact (bind_assoc mb (fun b=>f b a) (fun b=>l.foldlM f b)).symm.trans (ih _)
theorem basicFoldrMPA {α:Type u} {β:Type v} {m:Type v→Type w} [Monad m] [LawfulMonad m] (shift:VecShift) (zero:VecZero) (strict:SortStrict) (f:α→β→m β) (b:β) (l:List α) :
    l.foldrM f b=l.foldr (fun a mb=>mb >>= f a) (pure b) := by
  have h:=basicFoldlMFromCF (fun b a=>f a b) l.reverse (pure b)
  rw [pure_bind] at h
  exact h.trans (basicReverseFoldlPA shift zero strict (fun a mb=>mb >>= f a) (pure b) l)
theorem basicFoldlMPA {α:Type u} {β:Type v} {m:Type v→Type w} [Monad m] [LawfulMonad m] (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:β→α→m β) (b:β) (l:List α) :
    l.foldlM f b=l.foldl (fun mb a=>mb >>= fun b=>f b a) (pure b) := by
  have h:=basicFoldrMPA shift zero strict (fun a b=>f b a) b l.reverse
  change l.reverse.reverse.foldlM f b=l.reverse.foldr (fun a mb=>mb >>= fun b=>f b a) (pure b) at h
  rw [basicReverseInvPA shift zero comp] at h
  have hf:=basicReverseFoldlPA shift zero strict (fun a mb=>mb >>= fun b=>f b a) (pure b) l.reverse
  rw [basicReverseInvPA shift zero comp] at hf
  exact h.trans hf.symm
end Peanlib.ScopeListSum
