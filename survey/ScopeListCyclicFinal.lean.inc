namespace Peanlib.ScopeListSum
universe u v

def rotCycZip {α:Type u} (l:List α) := (List.zipWith (·++·) l.tails l.inits).dropLast

theorem rotCycZipLen {α:Type u} (size:RotCyclicSize) (l:List α) : (rotCycZip l).length=l.length := by
  let T:=List.zipWith (·++·) l.tails l.inits
  have e:T.length=l.length+1:=(rotZipLen (·++·) l.tails l.inits ((rotTailsLen l).trans (rotInitsLen l).symm)).trans (rotTailsLen l)
  have h:1≤T.length:=e.symm ▸ Nat.succ_le_succ (Nat.zero_le _)
  have hd:T.dropLast.length+1=T.length:= (congrArg (fun n=>n+1) (rotDropLastLen T)).trans ((Nat.add_comm (T.length-1) 1).trans (addSub h))
  exact size l.length T.length T.dropLast.length e hd

theorem rotCycZipGet {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (l:List α) (i:Nat) (hi:i<l.length) :
    (rotCycZip l).rotGetOpt i=some (l.rotate i) := by
  have h:i<(rotCycZip l).length:=(rotCycZipLen size l).symm ▸ hi
  let T:=List.zipWith (·++·) l.tails l.inits
  have hT:i<T.dropLast.length:=h
  change T.dropLast.rotGetOpt i=_
  rw [rotDropLastGet T i hT]
  change (List.zipWith (·++·) l.tails l.inits).rotGetOpt i=_
  rw [rotZipGet,rotTailsGet l i (Nat.le_of_lt hi),rotInitsGet l i (Nat.le_of_lt hi),rotFullDropTake small multiple l i (Nat.le_of_lt hi)]
  rfl

theorem rotCycNativeForm {α:Type u} (small:RotSmall) (multiple:RotMultiple) (size:RotCyclicSize) (l:List α) (hn:l≠[]) :
    l.cyclicPermutations=rotCycZip l := by
  apply rotExtOpt
  intro i
  have e1:=rotCycLen size l hn
  have e2:=rotCycZipLen size l
  by_cases h:i<l.length
  · exact (rotCycGetOpt small multiple size l i (e1.symm ▸ h)).trans (rotCycZipGet small multiple size l i h).symm
  · have h':l.length≤i:=Nat.le_of_not_gt h
    exact (rotOptNone _ _ (e1.symm ▸ h')).trans (rotOptNone _ _ (e2.symm ▸ h')).symm

theorem rotRangeLoopForward (n:Nat) (acc:List Nat) (i:Nat) (h:i∈List.range.loop n acc) : i<n∨i∈acc := by
  induction n generalizing acc with
  | zero=>exact Or.inr h
  | succ n ih=>
    change i∈List.range.loop n (n::acc) at h
    cases ih (n::acc) h with
    | inl h=>exact Or.inl (Nat.lt_trans h (Nat.lt_succ_self n))
    | inr h=>cases h with
      | head=>exact Or.inl (Nat.lt_succ_self _)
      | tail _ h=>exact Or.inr h

theorem rotRangeLoopAcc (n:Nat) (acc:List Nat) (i:Nat) (h:i∈acc) : i∈List.range.loop n acc := by
  induction n generalizing acc with
  | zero=>exact h
  | succ n ih=>exact ih (n::acc) (.tail _ h)

theorem rotRangeLoopBack (n:Nat) (acc:List Nat) (i:Nat) (h:i<n) : i∈List.range.loop n acc := by
  induction n generalizing acc with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    change i∈List.range.loop n (n::acc)
    by_cases e:i=n
    · subst i
      exact rotRangeLoopAcc n (n::acc) n (.head _)
    · exact ih (n::acc) (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)

theorem rotRangeMem (n i:Nat) : i∈List.range n↔i<n := by
  constructor
  · intro h
    cases rotRangeLoopForward n [] i h with | inl h=>exact h | inr h=>exact nomatch h
  · exact rotRangeLoopBack n [] i

theorem rotMapMemPush {α:Type u} {β:Type v} (f:α→β) {l:List α} {a:α} (h:a∈l) : f a∈l.map f := by
  induction h with
  | head=>exact .head _
  | tail _ _ ih=>exact .tail _ ih

theorem rotMapMemOrigin {α:Type u} {β:Type v} (f:α→β) (l:List α) (b:β) (h:b∈l.map f) : ∃ a,a∈l∧f a=b := by
  induction l with
  | nil=>exact nomatch h
  | cons a l ih=>
    change b∈f a::l.map f at h
    cases h with
    | head=>exact ⟨a,.head _,rfl⟩
    | tail _ h=>
      obtain ⟨x,hx,e⟩:=ih h
      exact ⟨x,.tail _ hx,e⟩

theorem rotIsRangeValue {α:Type u} (idem:RotIdem) (part:RotPartition) (l r:List α) :
    l.IsRotated r↔r∈(List.range (l.length+1)).map (fun n=>l.rotate n) := by
  constructor
  · intro h
    obtain ⟨n,hn,e⟩:=(rotIsBound idem part l r).mp h
    exact e ▸ rotMapMemPush (fun n=>l.rotate n) ((rotRangeMem _ _).mpr (Nat.lt_succ_of_le hn))
  · intro h
    obtain ⟨n,hn,e⟩:=rotMapMemOrigin (fun n=>l.rotate n) _ r h
    exact (rotIsBound idem part l r).mpr ⟨n,Nat.le_of_lt_succ ((rotRangeMem _ _).mp hn),e⟩

theorem rotLastSplit {α:Type u} (l:List α) (h:l≠[]) : l.dropLast++[l.getLast h]=l := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>
      have hn:(b::l:List α)≠[]:=fun h=>by cases h
      change a::((b::l).dropLast++[(b::l).getLast hn])=a::b::l
      exact congrArg (List.cons a) (ih hn)

theorem rotLastIsRot {α:Type u} (small:RotSmall) (multiple:RotMultiple) (l:List α) (h:l≠[]) :
    (l.getLast h::l.dropLast).IsRotated l :=
  ⟨1,(rotAppendLength small multiple [l.getLast h] l.dropLast).trans (rotLastSplit l h)⟩

theorem rotDropTailIsRot {α:Type u} (small:RotSmall) (multiple:RotMultiple) (l:List α) (h:l≠[]) (e:l.head h=l.getLast h) :
    l.dropLast.IsRotated l.tail := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>
    cases l with
    | nil=>exact rotIsRefl small []
    | cons b l=>
      have hn:(b::l:List α)≠[]:=fun h=>by cases h
      change a=(b::l).getLast hn at e
      change (a::(b::l).dropLast).IsRotated (b::l)
      rw [e]
      exact rotLastIsRot small multiple (b::l) hn
end Peanlib.ScopeListSum
