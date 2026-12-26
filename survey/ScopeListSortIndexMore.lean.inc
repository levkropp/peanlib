namespace Peanlib.ScopeListSum
universe u
theorem sortLTWeakPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) (h:sortLTCF l) : sortLECF l :=
  (sortWeakIndexPA strict (·≤·) le_refl l).mpr (fun i j hlt=>le_of_lt (h i j hlt))
theorem sortGTWeakPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) (h:sortGTCF l) : sortGECF l :=
  (sortWeakIndexPA strict (·≥·) le_refl l).mpr (fun i j hlt=>le_of_lt (h i j hlt))
theorem sortLTNodupPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:sortLTCF l) :
    l.Nodup := by
  apply (sortPairIndexPA shift unshift zero (·≠·) l).mpr
  intro i j hlt he
  have hs:=h i j hlt
  rw [he] at hs
  exact lt_irrefl _ hs
theorem sortGTNodupPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:sortGTCF l) :
    l.Nodup := by
  apply (sortPairIndexPA shift unshift zero (·≠·) l).mpr
  intro i j hlt he
  have hs:=h i j hlt
  rw [he] at hs
  exact lt_irrefl _ hs
end Peanlib.ScopeListSum
