namespace Peanlib.ScopeListSum
universe u
theorem sortLESamePA {α:Type u} [PartialOrder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict)
    (l t:List α) (hp:sortLECF l) (hq:sortLECF t) (h:List.Perm l t) : l=t := by
  let _ : Std.Antisymm (fun a b:α=>a≤b):=⟨fun a b hab hba=>le_antisymm hab hba⟩
  exact sortPermUniquePA shift unshift zero (·≤·) l t ((sortLEPairPA shift unshift zero strict l).mp hp) ((sortLEPairPA shift unshift zero strict t).mp hq) h
theorem sortGESamePA {α:Type u} [PartialOrder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict)
    (l t:List α) (hp:sortGECF l) (hq:sortGECF t) (h:List.Perm l t) : l=t := by
  let _ : Std.Antisymm (fun a b:α=>a≥b):=⟨fun a b hab hba=>le_antisymm hba hab⟩
  exact sortPermUniquePA shift unshift zero (·≥·) l t ((sortGEPairPA shift unshift zero strict l).mp hp) ((sortGEPairPA shift unshift zero strict t).mp hq) h
theorem sortLTSamePA {α:Type u} [PartialOrder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (l t:List α) (hp:sortLTCF l) (hq:sortLTCF t) (h:∀ x∈l,x∈t) (hr:∀ x∈t,x∈l) : l=t := by
  let _ : Std.Antisymm (fun a b:α=>a<b):=⟨fun a b hab hba=>False.elim (lt_irrefl a (lt_trans hab hba))⟩
  let _ : Std.Irrefl (fun a b:α=>a<b):=⟨lt_irrefl⟩
  exact sortSubsetUniquePA shift unshift zero (·<·) l t ((sortLTPairPA shift unshift zero l).mp hp) ((sortLTPairPA shift unshift zero t).mp hq) h hr
theorem sortGTSamePA {α:Type u} [PartialOrder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (l t:List α) (hp:sortGTCF l) (hq:sortGTCF t) (h:∀ x∈l,x∈t) (hr:∀ x∈t,x∈l) : l=t := by
  let _ : Std.Antisymm (fun a b:α=>a>b):=⟨fun a b hab hba=>False.elim (lt_irrefl a (lt_trans hba hab))⟩
  let _ : Std.Irrefl (fun a b:α=>a>b):=⟨lt_irrefl⟩
  exact sortSubsetUniquePA shift unshift zero (·>·) l t ((sortGTPairPA shift unshift zero l).mp hp) ((sortGTPairPA shift unshift zero t).mp hq) h hr
theorem sortReversePermCF {α:Type u} (l:List α) : List.Perm l.reverse l := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    rw [rotReverseCons]
    exact (rotAppendSinglePerm a l.reverse).trans (List.Perm.cons a ih)
theorem sortLEReverseSamePA {α:Type u} [PartialOrder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (rev:SortReverseOrder)
    (l t:List α) (h:List.Perm l t) (hp:sortLECF l) (hq:sortGECF t) : l=t.reverse :=
  sortLESamePA shift unshift zero strict l t.reverse hp ((sortLEReversePA shift unshift zero strict comp rev t).mpr hq) (h.trans (sortReversePermCF t).symm)
theorem sortLTReverseSamePA {α:Type u} [PartialOrder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (rev:SortReverseOrder)
    (l t:List α) (hm:∀ a:α,a∈l↔a∈t) (hp:sortLTCF l) (hq:sortGTCF t) : l=t.reverse :=
  sortLTSamePA shift unshift zero l t.reverse hp ((sortLTReversePA shift unshift zero comp rev t).mpr hq)
    (fun a h=>rotPermMem (sortReversePermCF t).symm ((hm a).mp h))
    (fun a h=>(hm a).mpr (rotPermMem (sortReversePermCF t) h))
theorem sortGTReverseSamePA {α:Type u} [PartialOrder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (rev:SortReverseOrder)
    (l t:List α) (hm:∀ a:α,a∈l↔a∈t) (hp:sortGTCF l) (hq:sortLTCF t) : l=t.reverse :=
  sortGTSamePA shift unshift zero l t.reverse hp ((sortGTReversePA shift unshift zero comp rev t).mpr hq)
    (fun a h=>rotPermMem (sortReversePermCF t).symm ((hm a).mp h))
    (fun a h=>(hm a).mpr (rotPermMem (sortReversePermCF t) h))
theorem sortLESubpermPA {α:Type u} [PartialOrder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict)
    (l t:List α) (h:List.Subperm l t) (hp:sortLECF l) (hq:sortLECF t) : List.Sublist l t := by
  let _ : Std.Antisymm (fun a b:α=>a≤b):=⟨fun a b hab hba=>le_antisymm hab hba⟩
  exact sortSubpermUniquePA shift unshift zero (·≤·) l t h ((sortLEPairPA shift unshift zero strict l).mp hp) ((sortLEPairPA shift unshift zero strict t).mp hq)
theorem sortGESubpermPA {α:Type u} [PartialOrder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict)
    (l t:List α) (h:List.Subperm l t) (hp:sortGECF l) (hq:sortGECF t) : List.Sublist l t := by
  let _ : Std.Antisymm (fun a b:α=>a≥b):=⟨fun a b hab hba=>le_antisymm hba hab⟩
  exact sortSubpermUniquePA shift unshift zero (·≥·) l t h ((sortGEPairPA shift unshift zero strict l).mp hp) ((sortGEPairPA shift unshift zero strict t).mp hq)
end Peanlib.ScopeListSum
