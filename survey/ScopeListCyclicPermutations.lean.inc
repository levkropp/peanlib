namespace Peanlib.ScopeListSum
universe u
abbrev RotCyclicSize := ∀ m t d : Nat,t=m+1→d+1=t→d=m

theorem rotTailsLen {α:Type u} (l:List α) : l.tails.length=l.length+1 := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg Nat.succ ih
theorem rotInitsLen {α:Type u} (l:List α) : l.inits.length=l.length+1 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ ((rotMapLen (List.cons a) l.inits).trans ih)

theorem rotTailsGet {α:Type u} (l:List α) (i:Nat) (hi:i≤l.length) : l.tails.rotGetOpt i=some (l.drop i) := by
  induction l generalizing i with
  | nil=>cases i with | zero=>rfl | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.le_of_succ_le_succ hi)

theorem rotInitsGet {α:Type u} (l:List α) (i:Nat) (hi:i≤l.length) : l.inits.rotGetOpt i=some (l.take i) := by
  induction l generalizing i with
  | nil=>cases i with | zero=>rfl | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      change (l.inits.map (List.cons a)).rotGetOpt i=some (a::l.take i)
      rw [rotMapGet,ih i (Nat.le_of_succ_le_succ hi)]
      rfl

theorem rotDropLastLen {α:Type u} (l:List α) : l.dropLast.length=l.length-1 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact congrArg Nat.succ ih

theorem rotDropLastGet {α:Type u} (l:List α) (i:Nat) (hi:i<l.dropLast.length) : l.dropLast.rotGetOpt i=l.rotGetOpt i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ hi)
    | cons b l=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem rotCycLenCons {α:Type u} (size:RotCyclicSize) (a:α) (l:List α) :
    (a::l).cyclicPermutations.length=(a::l).length := by
  let L:=a::l
  let T:=List.zipWith (·++·) L.tails L.inits
  have e:T.length=L.length+1:=(rotZipLen (·++·) L.tails L.inits ((rotTailsLen L).trans (rotInitsLen L).symm)).trans (rotTailsLen L)
  have h:1≤T.length:=e.symm ▸ Nat.succ_le_succ (Nat.zero_le _)
  have hd:T.dropLast.length+1=T.length:= (congrArg (fun n=>n+1) (rotDropLastLen T)).trans ((Nat.add_comm (T.length-1) 1).trans (addSub h))
  exact size L.length T.length T.dropLast.length e hd

theorem rotCycLen {α:Type u} (size:RotCyclicSize) (l:List α) (h:l≠[]) : l.cyclicPermutations.length=l.length := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>exact rotCycLenCons size a l

theorem rotCycPos {α:Type u} (size:RotCyclicSize) (l:List α) : 0<l.cyclicPermutations.length := by
  cases l with
  | nil=>exact Nat.succ_pos _
  | cons a l=>exact (rotCycLenCons size a l).symm ▸ Nat.succ_pos _

theorem rotCycNonempty {α:Type u} (size:RotCyclicSize) (l:List α) : l.cyclicPermutations≠[] := by
  intro e
  exact Nat.not_lt_zero _ ((congrArg List.length e) ▸ rotCycPos size l)

theorem rotCycGetOpt {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (l:List α) (i:Nat) (hi:i<l.cyclicPermutations.length) :
    l.cyclicPermutations.rotGetOpt i=some (l.rotate i) := by
  cases l with
  | nil=>
    cases i with
    | zero=>rfl
    | succ i=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
  | cons a l=>
    let L:=a::l
    let T:=List.zipWith (·++·) L.tails L.inits
    have hi':i<L.length:=(rotCycLenCons size a l) ▸ hi
    have hT:i<T.dropLast.length:=hi
    change T.dropLast.rotGetOpt i=some (L.rotate i)
    rw [rotDropLastGet T i hT]
    change (List.zipWith (·++·) L.tails L.inits).rotGetOpt i=_
    rw [rotZipGet,rotTailsGet L i (Nat.le_of_lt hi'),rotInitsGet L i (Nat.le_of_lt hi'),rotFullDropTake small multiple L i (Nat.le_of_lt hi')]
    rfl

theorem rotCycGet {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (l:List α) (i:Nat) (hi:i<l.cyclicPermutations.length) :
    l.cyclicPermutations.get ⟨i,hi⟩=l.rotate i := by
  apply Option.some.inj
  rw [←rotGetSome]
  exact rotCycGetOpt small multiple size l i hi

theorem rotCycHeadOpt {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (l:List α) :
    l.cyclicPermutations.head?=some l := by
  rw [rotHeadGet,rotCycGetOpt small multiple size l 0 (rotCycPos size l),rotZeroValue small]

theorem rotHeadSome {α:Type u} (l:List α) (h:l≠[]) : l.head?=some (l.head h) := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl

theorem rotCycHead {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (l:List α) :
    l.cyclicPermutations.head (rotCycNonempty size l)=l :=
  Option.some.inj ((rotHeadSome _ _).symm.trans (rotCycHeadOpt small multiple size l))

theorem rotCycInjective {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (l r:List α) (h:l.cyclicPermutations=r.cyclicPermutations) : l=r :=
  Option.some.inj ((rotCycHeadOpt small multiple size l).symm.trans ((congrArg List.head? h).trans (rotCycHeadOpt small multiple size r)))

theorem rotCycSelfMem {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (l:List α) : l∈l.cyclicPermutations := by
  have h:=rotGetMem l.cyclicPermutations 0 (rotCycPos size l)
  rw [rotCycGet small multiple size,rotZeroValue small] at h
  exact h

theorem rotCycMemLen {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (part:RotPartition) {l r:List α} (h:r∈l.cyclicPermutations) : r.length=l.length := by
  obtain ⟨i,hi,e⟩:=rotMemGet h
  have h:= (rotCycGet small multiple size l i hi).symm.trans e
  exact (congrArg List.length h.symm).trans (rotLengthPA part l i)
end Peanlib.ScopeListSum
