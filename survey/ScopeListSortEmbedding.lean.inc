namespace Peanlib.ScopeListSum
universe u v
theorem sortMapLtFromLE {α:Type u} {β:Type v} [Preorder α] [Preorder β] (f:α→β)
    (h:∀ a b,f a≤f b↔a≤b) (a b:α) : f a<f b↔a<b := by
  constructor
  · intro hab
    exact lt_of_le_not_ge ((h a b).mp (le_of_lt hab)) (fun hba=>(not_le_of_gt hab) ((h b a).mpr hba))
  · intro hab
    exact lt_of_le_not_ge ((h a b).mpr (le_of_lt hab)) (fun hba=>(not_le_of_gt hab) ((h b a).mp hba))
theorem sortMapLtFromGE {α:Type u} {β:Type v} [Preorder α] [Preorder β] (f:α→β)
    (h:∀ a b,f a≤f b↔b≤a) (a b:α) : f a<f b↔b<a := by
  constructor
  · intro hab
    exact lt_of_le_not_ge ((h a b).mp (le_of_lt hab)) (fun hba=>(not_le_of_gt hab) ((h b a).mpr hba))
  · intro hab
    exact lt_of_le_not_ge ((h a b).mpr (le_of_lt hab)) (fun hba=>(not_le_of_gt hab) ((h b a).mp hba))
theorem sortStrictMonoWeakIff {α:Type u} {β:Type v} [PartialOrder α] [DecidableEq α] [Preorder β] (f:α→β)
    (total:∀ a b:α,a≤b∨b≤a) (h:∀ a b:α,a<b→f a<f b) (a b:α) : f a≤f b↔a≤b := by
  constructor
  · intro hf
    cases total a b with
    | inl le=>exact le
    | inr ge=>
      by_cases e:a=b
      · exact e ▸ le_refl a
      · exact False.elim (not_le_of_gt (h b a (lt_of_le_of_ne ge (fun he=>e he.symm))) hf)
  · intro le
    by_cases e:a=b
    · exact e ▸ le_refl (f a)
    · exact le_of_lt (h a b (lt_of_le_of_ne le e))
theorem sortStrictAntiWeakIff {α:Type u} {β:Type v} [PartialOrder α] [DecidableEq α] [Preorder β] (f:α→β)
    (total:∀ a b:α,a≤b∨b≤a) (h:∀ a b:α,a<b→f b<f a) (a b:α) : f a≤f b↔b≤a := by
  constructor
  · intro hf
    cases total b a with
    | inl le=>exact le
    | inr ge=>
      by_cases e:a=b
      · exact e ▸ le_refl a
      · exact False.elim (not_le_of_gt (h a b (lt_of_le_of_ne ge e)) hf)
  · intro le
    by_cases e:a=b
    · exact e ▸ le_refl (f a)
    · exact le_of_lt (h b a (lt_of_le_of_ne le (fun he=>e he.symm)))
theorem sortLEMapSamePA {α:Type u} {β:Type v} [Preorder α] [Preorder β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict)
    (f:α→β) (l:List α) (h:∀ a b,f a≤f b↔a≤b) :
    sortLECF (l.map f)↔sortLECF l :=
  (sortLEPairPA shift unshift zero strict _).trans ((sortPairMapPA shift unshift zero (·≤·) (·≤·) f l h).trans (sortLEPairPA shift unshift zero strict l).symm)
theorem sortLEMapOppPA {α:Type u} {β:Type v} [Preorder α] [Preorder β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict)
    (f:α→β) (l:List α) (h:∀ a b,f a≤f b↔a≥b) :
    sortLECF (l.map f)↔sortGECF l :=
  (sortLEPairPA shift unshift zero strict _).trans ((sortPairMapPA shift unshift zero (·≥·) (·≤·) f l h).trans (sortGEPairPA shift unshift zero strict l).symm)
theorem sortGEMapSamePA {α:Type u} {β:Type v} [Preorder α] [Preorder β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict)
    (f:α→β) (l:List α) (h:∀ a b,f a≥f b↔a≥b) :
    sortGECF (l.map f)↔sortGECF l :=
  (sortGEPairPA shift unshift zero strict _).trans ((sortPairMapPA shift unshift zero (·≥·) (·≥·) f l h).trans (sortGEPairPA shift unshift zero strict l).symm)
theorem sortGEMapOppPA {α:Type u} {β:Type v} [Preorder α] [Preorder β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict)
    (f:α→β) (l:List α) (h:∀ a b,f a≥f b↔a≤b) :
    sortGECF (l.map f)↔sortLECF l :=
  (sortGEPairPA shift unshift zero strict _).trans ((sortPairMapPA shift unshift zero (·≤·) (·≥·) f l h).trans (sortLEPairPA shift unshift zero strict l).symm)
theorem sortLTMapSamePA {α:Type u} {β:Type v} [Preorder α] [Preorder β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (f:α→β) (l:List α) (h:∀ a b,f a<f b↔a<b) :
    sortLTCF (l.map f)↔sortLTCF l :=
  (sortLTPairPA shift unshift zero _).trans ((sortPairMapPA shift unshift zero (·<·) (·<·) f l h).trans (sortLTPairPA shift unshift zero l).symm)
theorem sortLTMapOppPA {α:Type u} {β:Type v} [Preorder α] [Preorder β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (f:α→β) (l:List α) (h:∀ a b,f a<f b↔a>b) :
    sortLTCF (l.map f)↔sortGTCF l :=
  (sortLTPairPA shift unshift zero _).trans ((sortPairMapPA shift unshift zero (·>·) (·<·) f l h).trans (sortGTPairPA shift unshift zero l).symm)
theorem sortGTMapSamePA {α:Type u} {β:Type v} [Preorder α] [Preorder β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (f:α→β) (l:List α) (h:∀ a b,f a>f b↔a>b) :
    sortGTCF (l.map f)↔sortGTCF l :=
  (sortGTPairPA shift unshift zero _).trans ((sortPairMapPA shift unshift zero (·>·) (·>·) f l h).trans (sortGTPairPA shift unshift zero l).symm)
theorem sortGTMapOppPA {α:Type u} {β:Type v} [Preorder α] [Preorder β] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (f:α→β) (l:List α) (h:∀ a b,f a>f b↔a<b) :
    sortGTCF (l.map f)↔sortLTCF l :=
  (sortGTPairPA shift unshift zero _).trans ((sortPairMapPA shift unshift zero (·<·) (·>·) f l h).trans (sortLTPairPA shift unshift zero l).symm)
def sortLinearMonoCF {α:Type u} {β:Type v} (g:LinearOrder α) [Preorder β] (f:α→β) : Prop := ∀ a b,sortLinearLT g a b→f a<f b
def sortLinearAntiCF {α:Type u} {β:Type v} (g:LinearOrder α) [Preorder β] (f:α→β) : Prop := ∀ a b,sortLinearLT g a b→f b<f a
theorem sortLinearMonoWeakIff {α:Type u} {β:Type v} (g:LinearOrder α) [p:Preorder β] (f:α→β) (h:sortLinearMonoCF g f) (a b:α) :
    f a≤f b↔sortLinearLE g a b :=
  @sortStrictMonoWeakIff α β (@LinearOrder.toPartialOrder α g) (@LinearOrder.toDecidableEq α g) p f (@LinearOrder.le_total α g) h a b
theorem sortLinearAntiWeakIff {α:Type u} {β:Type v} (g:LinearOrder α) [p:Preorder β] (f:α→β) (h:sortLinearAntiCF g f) (a b:α) :
    f a≤f b↔sortLinearLE g b a :=
  @sortStrictAntiWeakIff α β (@LinearOrder.toPartialOrder α g) (@LinearOrder.toDecidableEq α g) p f (@LinearOrder.le_total α g) h a b
end Peanlib.ScopeListSum
