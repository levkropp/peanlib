namespace Peanlib.ScopeListSum
universe u v w

theorem rotGetAtEq {α:Type u} {l r:List α} (e:l=r) (i:Nat) (h1:i<l.length) (h2:i<r.length) : l.get ⟨i,h1⟩=r.get ⟨i,h2⟩ := by cases e;rfl

theorem rotBackIndex {α:Type u} (l:List α) (n i:Nat) (hi:i<l.length) :
  (l.length-n%l.length+i)%l.length<(l.rotate n).length :=
  (rotLengthValue l n).symm ▸ Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)

theorem rotGetBackValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (l:List α) (n i:Nat) (hi:i<l.length) :
    l.get ⟨i,hi⟩=(l.rotate n).get ⟨(l.length-n%l.length+i)%l.length,rotBackIndex l n i hi⟩ := by
  let d:=l.length-n%l.length
  let r:=l.rotate n
  have eq:(r.rotate d)=l:=rotInverseValue small red wrap comp inv l n
  have hi':i<(r.rotate d).length:=eq.symm ▸ hi
  have e:=rotGetDirectValue small red wrap r d i hi'
  have he:l.get ⟨i,hi⟩=(r.rotate d).get ⟨i,hi'⟩:=rotGetAtEq eq.symm i hi hi'
  -- transport indices separately through the proven length and commutativity of addition
  let j:=(i+d)%r.length
  have hj:j<r.length:=rotOutputIndex r d i hi'
  have jEq:j=(d+i)%l.length:=by
    dsimp [j,r]
    rw [rotLengthValue,Nat.add_comm i d]
  exact he.trans (e.trans (congrArg r.get (Fin.ext jEq)))

theorem rotRepLen {α:Type u} (a:α) (k:Nat) : (List.replicate k a).length=k := by
  induction k with | zero=>rfl | succ k ih=>exact congrArg Nat.succ ih

theorem rotRepGet {α:Type u} (a:α) (k i:Nat) (hi:i<k) : (List.replicate k a).rotGetOpt i=some a := by
  induction k generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ k ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem rotRepValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (a:α) (k n:Nat) : (List.replicate k a).rotate n=List.replicate k a := by
  let l:=List.replicate k a
  apply rotExtOpt
  intro i
  by_cases hi:i<k
  · have hi':i<l.length:=(rotRepLen a k).symm ▸ hi
    rw [rotGetValue small red wrap l n i hi',rotRepLen]
    have hi2:(i+n)%k<k:=Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
    exact (rotRepGet a k _ hi2).trans (rotRepGet a k i hi).symm
  · have hk:k≤i:=Nat.le_of_not_gt hi
    have h1:(l.rotate n).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotLengthValue l n).trans (rotRepLen a k))) hk
    have h2:l.length≤i:=Eq.mpr (congrArg (fun z=>z≤i) (rotRepLen a k)) hk
    rw [rotOptNone _ _ h1,rotOptNone _ _ h2]

theorem rotAllSelfRep {α:Type u} [Nonempty α] (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (l:List α) :
    (∀ n,l.rotate n=l) ↔ ∃ a:α,l=List.replicate l.length a := by
  constructor
  · intro h
    cases l with
    | nil=>exact Nonempty.elim ‹Nonempty α› (fun a=>⟨a,rfl⟩)
    | cons a l=>
      refine ⟨a,rotExtOpt _ _ ?_⟩
      intro i
      let L:=a::l
      by_cases hi:i<L.length
      · have e:=rotHeadValue small red wrap L i hi
        rw [h i] at e
        exact e.symm.trans (rotRepGet a L.length i hi).symm
      · have hk:L.length≤i:=Nat.le_of_not_gt hi
        exact (rotOptNone L i hk).trans (rotOptNone (List.replicate L.length a) i ((rotRepLen a L.length).symm ▸ hk)).symm
  · intro h n
    obtain ⟨a,e⟩:=h
    exact (congrArg (fun t:List α=>t.rotate n) e).trans ((rotRepValue small red wrap a l.length n).trans e.symm)

theorem rotOneSelfRep {α:Type u} [Nonempty α] (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (l:List α) :
    l.rotate 1=l ↔ ∃ a:α,l=List.replicate l.length a := by
  constructor
  · intro h
    apply (rotAllSelfRep small red wrap l).mp
    intro n
    induction n with
    | zero=>exact rotZeroValue small l
    | succ n ih=>
      rw [←rotComposeValue small red wrap comp,ih,h]
  · intro h
    exact (rotAllSelfRep small red wrap l).mpr h 1

theorem rotMapLen {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg Nat.succ ih

theorem rotMapGet {α:Type u} {β:Type v} (f:α→β) (l:List α) (i:Nat) :
    (l.map f).rotGetOpt i=(l.rotGetOpt i).map f := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i

theorem rotMapValue {α:Type u} {β:Type v} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (f:α→β) (l:List α) (n:Nat) :
    (l.map f).rotate n=(l.rotate n).map f := by
  apply rotExtOpt
  intro i
  by_cases hi:i<l.length
  · have hi':i<(l.map f).length:=(rotMapLen f l).symm ▸ hi
    rw [rotGetValue small red wrap _ _ _ hi',rotMapLen,rotMapGet,rotMapGet,rotGetValue small red wrap _ _ _ hi]
  · have hk:l.length≤i:=Nat.le_of_not_gt hi
    have h1:((l.map f).rotate n).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotLengthValue (l.map f) n).trans (rotMapLen f l))) hk
    have h2:((l.rotate n).map f).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotMapLen f (l.rotate n)).trans (rotLengthValue l n))) hk
    rw [rotOptNone _ _ h1,rotOptNone _ _ h2]

theorem rotIsMap {α:Type u} {β:Type v} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) {l r:List α} (h:l.IsRotated r) (f:α→β) : (l.map f).IsRotated (r.map f) := by
  obtain ⟨n,e⟩:=h
  exact ⟨n,(rotMapValue small red wrap f l n).trans (congrArg (List.map f) e)⟩

def rotZipOpt {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (a:Option α) (b:Option β) : Option γ :=
  match a with | none=>none | some x=>match b with | none=>none | some y=>some (f x y)

theorem rotZipLen {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) (h:l.length=r.length) :
    (List.zipWith f l r).length=l.length := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>exact congrArg Nat.succ (ih r (Nat.succ.inj h))

theorem rotZipGet {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) (i:Nat) :
    (List.zipWith f l r).rotGetOpt i=rotZipOpt f (l.rotGetOpt i) (r.rotGetOpt i) := by
  induction l generalizing r i with
  | nil=>cases r <;> cases i <;> rfl
  | cons a l ih=>
    cases r with
    | nil=>cases i with
      | zero=>rfl
      | succ i=>change none=rotZipOpt f (l.rotGetOpt i) none; cases l.rotGetOpt i <;> rfl
    | cons b r=>cases i with | zero=>rfl | succ i=>exact ih r i

theorem rotZipValue {α:Type u} {β:Type v} {γ:Type w} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (f:α→β→γ) (l:List α) (r:List β) (n:Nat) (h:l.length=r.length) :
    (List.zipWith f l r).rotate n=List.zipWith f (l.rotate n) (r.rotate n) := by
  apply rotExtOpt
  intro i
  have hrlen:(l.rotate n).length=(r.rotate n).length:=(rotLengthValue l n).trans (h.trans (rotLengthValue r n).symm)
  by_cases hi:i<l.length
  · have hi':i<(List.zipWith f l r).length:=(rotZipLen f l r h).symm ▸ hi
    have hir:i<r.length:=h ▸ hi
    rw [rotGetValue small red wrap _ _ _ hi',rotZipLen f l r h,rotZipGet,rotZipGet,rotGetValue small red wrap l n i hi,rotGetValue small red wrap r n i hir,h]
  · have hk:l.length≤i:=Nat.le_of_not_gt hi
    have h1:((List.zipWith f l r).rotate n).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotLengthValue (List.zipWith f l r) n).trans (rotZipLen f l r h))) hk
    have h2:(List.zipWith f (l.rotate n) (r.rotate n)).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotZipLen f (l.rotate n) (r.rotate n) hrlen).trans (rotLengthValue l n))) hk
    rw [rotOptNone _ _ h1,rotOptNone _ _ h2]
end Peanlib.ScopeListSum
