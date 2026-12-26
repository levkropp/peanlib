namespace Peanlib.ScopeListSum
universe u
theorem sortLEChainPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortLECF l↔List.IsChain (·≤·) l :=
  (sortLEPairPA shift unshift zero strict l).trans (sortPairChainPA (·≤·) (fun _ _ _ h1 h2=>le_trans h1 h2) l)
theorem sortLEReversePA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (rev:SortReverseOrder) (l:List α) :
    sortLECF l.reverse↔sortGECF l :=
  (sortLEPairPA shift unshift zero strict l.reverse).trans ((sortReversePairPA shift unshift zero comp rev (·≤·) l).trans (sortGEPairPA shift unshift zero strict l).symm)
theorem sortLEMapIdPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortLECF (l.map (fun x:α=>x))↔sortLECF l :=
  (sortLEPairPA shift unshift zero strict _).trans ((sortPairMapPA shift unshift zero (·≤·) (·≤·) (fun x:α=>x) l (fun _ _=>Iff.rfl)).trans (sortLEPairPA shift unshift zero strict l).symm)
theorem sortGEChainPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortGECF l↔List.IsChain (·≥·) l :=
  (sortGEPairPA shift unshift zero strict l).trans (sortPairChainPA (·≥·) (fun _ _ _ h1 h2=>le_trans h2 h1) l)
theorem sortGEReversePA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (rev:SortReverseOrder) (l:List α) :
    sortGECF l.reverse↔sortLECF l :=
  (sortGEPairPA shift unshift zero strict l.reverse).trans ((sortReversePairPA shift unshift zero comp rev (·≥·) l).trans (sortLEPairPA shift unshift zero strict l).symm)
theorem sortGEMapIdPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortGECF (l.map (fun x:α=>x))↔sortGECF l :=
  (sortGEPairPA shift unshift zero strict _).trans ((sortPairMapPA shift unshift zero (·≥·) (·≥·) (fun x:α=>x) l (fun _ _=>Iff.rfl)).trans (sortGEPairPA shift unshift zero strict l).symm)
theorem sortLTChainPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortLTCF l↔List.IsChain (·<·) l :=
  (sortLTPairPA shift unshift zero l).trans (sortPairChainPA (·<·) (fun _ _ _ h1 h2=>lt_trans h1 h2) l)
theorem sortLTReversePA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (rev:SortReverseOrder) (l:List α) :
    sortLTCF l.reverse↔sortGTCF l :=
  (sortLTPairPA shift unshift zero l.reverse).trans ((sortReversePairPA shift unshift zero comp rev (·<·) l).trans (sortGTPairPA shift unshift zero l).symm)
theorem sortLTMapIdPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortLTCF (l.map (fun x:α=>x))↔sortLTCF l :=
  (sortLTPairPA shift unshift zero _).trans ((sortPairMapPA shift unshift zero (·<·) (·<·) (fun x:α=>x) l (fun _ _=>Iff.rfl)).trans (sortLTPairPA shift unshift zero l).symm)
theorem sortGTChainPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortGTCF l↔List.IsChain (·>·) l :=
  (sortGTPairPA shift unshift zero l).trans (sortPairChainPA (·>·) (fun _ _ _ h1 h2=>lt_trans h2 h1) l)
theorem sortGTReversePA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (rev:SortReverseOrder) (l:List α) :
    sortGTCF l.reverse↔sortLTCF l :=
  (sortGTPairPA shift unshift zero l.reverse).trans ((sortReversePairPA shift unshift zero comp rev (·>·) l).trans (sortLTPairPA shift unshift zero l).symm)
theorem sortGTMapIdPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortGTCF (l.map (fun x:α=>x))↔sortGTCF l :=
  (sortGTPairPA shift unshift zero _).trans ((sortPairMapPA shift unshift zero (·>·) (·>·) (fun x:α=>x) l (fun _ _=>Iff.rfl)).trans (sortGTPairPA shift unshift zero l).symm)
end Peanlib.ScopeListSum
