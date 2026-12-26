namespace Peanlib.ScopeListSum
universe u

theorem rotCycEmptyValue {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) : ([]:List α).cyclicPermutations=[[]] := by
  apply rotExtOpt
  intro i
  cases i with
  | zero=>exact (rotCycGetOpt small multiple size [] 0 (rotCycPos size [])).trans (congrArg some (rotZeroValue small []))
  | succ i=>rfl

theorem rotCycSingleValue {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (a:α) :
    [a].cyclicPermutations=[[a]] := by
  apply rotExtOpt
  intro i
  cases i with
  | zero=>exact (rotCycGetOpt small multiple size [a] 0 (rotCycPos size [a])).trans (congrArg some (rotZeroValue small [a]))
  | succ i=>
    have h:[a].cyclicPermutations.length≤i.succ:=Eq.mpr (congrArg (fun z=>z≤i.succ) (rotCycLenCons size a [])) (Nat.succ_le_succ (Nat.zero_le _))
    exact rotOptNone _ _ h

theorem rotCycRotateValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (idem:RotIdem) (comp:RotCompose) (part:RotPartition) (multiple:RotMultiple) (size:RotCyclicSize) (l:List α) (k:Nat) :
    (l.rotate k).cyclicPermutations=l.cyclicPermutations.rotate k := by
  cases l with
  | nil=>
    have e:([]:List α).rotate k=[]:=(rotNilIff part [] k).mpr rfl
    rw [e,rotCycEmptyValue small multiple size]
    exact (rotSingleton multiple ([]:List α) k).symm
  | cons a l=>
    let L:=a::l
    let R:=L.rotate k
    have hl:0<L.length:=Nat.succ_pos _
    have er:R.length=L.length:=rotLengthValue L k
    have hn:R≠[]:=by
      intro h
      exact Nat.not_lt_zero _ ((congrArg List.length h) ▸ (er.symm ▸ hl))
    have eC:L.cyclicPermutations.length=L.length:=rotCycLenCons size a l
    have eR:R.cyclicPermutations.length=L.length:=(rotCycLen size R hn).trans er
    have eD:(L.cyclicPermutations.rotate k).length=L.length:=(rotLengthValue L.cyclicPermutations k).trans eC
    change R.cyclicPermutations=L.cyclicPermutations.rotate k
    apply rotExtOpt
    intro i
    by_cases hi:i<L.length
    · have hiR:i<R.cyclicPermutations.length:=eR.symm ▸ hi
      have hiC:i<L.cyclicPermutations.length:=eC.symm ▸ hi
      have jLt:(i+k)%L.length<L.length:=Nat.mod_lt _ hl
      have jC:(i+k)%L.length<L.cyclicPermutations.length:=eC.symm ▸ jLt
      rw [rotCycGetOpt small multiple size R i hiR,rotGetValue small red wrap L.cyclicPermutations k i hiC,eC,rotCycGetOpt small multiple size L _ jC]
      change some ((L.rotate k).rotate i)=some (L.rotate ((i+k)%L.length))
      rw [rotComposeValue small red wrap comp,rotModValue idem L (i+k),Nat.add_comm k i]
    · have hi':L.length≤i:=Nat.le_of_not_gt hi
      have hR:R.cyclicPermutations.length≤i:=eR.symm ▸ hi'
      have hD:(L.cyclicPermutations.rotate k).length≤i:=eD.symm ▸ hi'
      rw [rotOptNone _ _ hR,rotOptNone _ _ hD]

theorem rotCycMembershipIff {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (idem:RotIdem) (comp:RotCompose) (part:RotPartition) (multiple:RotMultiple) (inv:RotInverse) (size:RotCyclicSize) (r l:List α) :
    r∈l.cyclicPermutations↔r.IsRotated l := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩:=rotMemGet h
    exact rotIsSymm small red wrap comp inv (show l.IsRotated r from ⟨i,(rotCycGet small multiple size l i hi).symm.trans e⟩)
  · intro h
    obtain ⟨n,e⟩:=rotIsSymm small red wrap comp inv h
    cases l with
    | nil=>
      have hr:r=[]:=e.symm.trans ((rotNilIff part [] n).mpr rfl)
      subst r
      exact rotCycSelfMem small multiple size []
    | cons a l=>
      let L:=a::l
      let j:=n%L.length
      have hj:j<L.length:=Nat.mod_lt _ (Nat.succ_pos _)
      have hi:j<L.cyclicPermutations.length:=(rotCycLenCons size a l).symm ▸ hj
      have he:L.cyclicPermutations.get ⟨j,hi⟩=r:=(rotCycGet small multiple size L j hi).trans ((rotModValue idem L n).trans e)
      exact he ▸ rotGetMem L.cyclicPermutations j hi

theorem rotCycNodupValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (idem:RotIdem) (multiple:RotMultiple) (size:RotCyclicSize) (l:List α) (hd:l.Nodup) : l.cyclicPermutations.Nodup := by
  cases l with
  | nil=>exact List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil
  | cons a l=>
    let L:=a::l
    apply rotNodupFromGet
    intro i j hi hj e
    have h1:i<L.length:=(rotCycLenCons size a l) ▸ hi
    have h2:j<L.length:=(rotCycLenCons size a l) ▸ hj
    have er:L.rotate i=L.rotate j:=(rotCycGet small multiple size L i hi).symm.trans (e.trans (rotCycGet small multiple size L j hj))
    have eq:=rotNodupCongr small red wrap idem L hd (fun h=>by change a::l=[] at h; cases h) i j er
    exact (rotSmallValue small i L.length h1).symm.trans (eq.trans (rotSmallValue small j L.length h2))

theorem rotCycIsRot {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (idem:RotIdem) (comp:RotCompose) (part:RotPartition) (multiple:RotMultiple) (size:RotCyclicSize) {l r:List α} (h:l.IsRotated r) :
    l.cyclicPermutations.IsRotated r.cyclicPermutations := by
  obtain ⟨n,e⟩:=h
  exact ⟨n,(rotCycRotateValue small red wrap idem comp part multiple size l n).symm.trans (congrArg List.cyclicPermutations e)⟩

theorem rotCycIsIff {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (idem:RotIdem) (comp:RotCompose) (part:RotPartition) (multiple:RotMultiple) (size:RotCyclicSize) (l r:List α) :
    l.cyclicPermutations.IsRotated r.cyclicPermutations↔l.IsRotated r := by
  constructor
  · intro h
    obtain ⟨n,e⟩:=h
    have er:(l.rotate n).cyclicPermutations=r.cyclicPermutations:=(rotCycRotateValue small red wrap idem comp part multiple size l n).trans e
    exact ⟨n,rotCycInjective small multiple size (l.rotate n) r er⟩
  · exact rotCycIsRot small red wrap idem comp part multiple size

theorem rotCycNilIff {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (l:List α) :
    l.cyclicPermutations=[[]]↔l=[] :=
  ⟨fun h=>rotCycInjective small multiple size l [] (h.trans (rotCycEmptyValue small multiple size).symm),fun h=> (congrArg List.cyclicPermutations h).trans (rotCycEmptyValue small multiple size)⟩

theorem rotCycSingletonIff {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (l:List α) (a:α) :
    l.cyclicPermutations=[[a]]↔l=[a] :=
  ⟨fun h=>rotCycInjective small multiple size l [a] (h.trans (rotCycSingleValue small multiple size a).symm),fun h=>(congrArg List.cyclicPermutations h).trans (rotCycSingleValue small multiple size a)⟩
end Peanlib.ScopeListSum
