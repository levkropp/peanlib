namespace Peanlib.ScopeListSum
universe u v
theorem rotPmapLen {α:Type u} {β:Type v} {p:α→Prop} (f:(a:α)→p a→β) (l:List α) (hp:∀ x∈l,p x) :
    (l.pmap f hp).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih (fun x hx=>hp x (List.Mem.tail a hx)))
def vecPmap {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (f:(a:α)→p a→β) (v:Vect α n) (hp:∀ x∈v.toList,p x) : Vect β n :=
  ⟨v.val.pmap f hp,(rotPmapLen f v.val hp).trans v.property⟩
theorem rotListGetMem {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.get ⟨i,hi⟩∈l := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>cases i with
    | zero=>exact List.Mem.head _
    | succ i=>exact List.Mem.tail _ (ih i (Nat.lt_of_succ_lt_succ hi))
theorem vecMemberGet {α:Type u} {n:Nat} (v:Vect α n) (i:Fin n) : v.get i∈v.toList :=
  rotListGetMem v.val i.val (v.property.symm ▸ i.isLt)
theorem rotPmapGet {α:Type u} {β:Type v} {p:α→Prop} (f:(a:α)→p a→β) (l:List α) (hp:∀ x∈l,p x)
    (i:Nat) (hi:i<l.length) :
    (l.pmap f hp).rotGetOpt i=some (f (l.get ⟨i,hi⟩) (hp _ (rotListGetMem l i hi))) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih (fun x hx=>hp x (List.Mem.tail a hx)) i (Nat.lt_of_succ_lt_succ hi)
theorem vecPmapGet {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (len:VecLenUnique) (f:(a:α)→p a→β) (v:Vect α n) (hp:∀ x∈v.toList,p x) (i:Fin n) :
    (vecPmap f v hp).get i=f (v.get i) (hp _ (vecMemberGet v i)) := by
  apply Option.some.inj
  rw [←vecOptChecked len (vecPmap f v hp) i.val i.isLt]
  exact rotPmapGet f v.val hp i.val ((vecLenValue len v).symm ▸ i.isLt)
theorem vecPmapListPA {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (len:VecLenUnique) (outside:VecOutside) (f:(a:α)→p a→β) (v:Vect α n) (hp:∀ x∈v.toList,p x) :
    (vecPmap f v hp).toList=v.toList.pmap f hp := by
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · change (vecPmap f v hp).val.rotGetOpt i=(v.val.pmap f hp).rotGetOpt i
    rw [vecOptChecked len _ i hi,vecPmapGet len f v hp ⟨i,hi⟩]
    exact (rotPmapGet f v.val hp i ((vecLenValue len v).symm ▸ hi)).symm
  · have h:n≤i:=(nLeIff _ _).mp (outside n i (fun e=>hi ((nLtIff _ _).mp e)))
    have he:(vecPmap f v hp).val.length≤i:=(vecLenValue len _).symm ▸ h
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm
theorem vecPmapConsProof {α:Type u} {n:Nat} {p:α→Prop} (a:α) (v:Vect α n) (ha:p a) (hp:∀ x∈v.toList,p x) :
    ∀ x∈(List.Vector.cons a v).toList,p x := by
  intro x h
  cases h with
  | head=>exact ha
  | tail _ h=>exact hp x h
theorem vecDepCongr {α:Type u} {β:Type v} {p:α→Prop} (f:(a:α)→p a→β) {x y:α} (h:x=y) (hx:p x) (hy:p y) : f x hx=f y hy := by cases h;rfl
theorem vecPmapCons {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (f:(a:α)→p a→β) (a:α) (v:Vect α n) (hp:∀ x∈(List.Vector.cons a v).toList,p x) :
    vecPmap f (List.Vector.cons a v) hp=List.Vector.cons (f a (hp _ (List.Mem.head _))) (vecPmap f v (fun x hx=>hp x (List.Mem.tail _ hx))) := by
  apply vecExt outside
  intro i
  obtain ⟨j,jh⟩:=i
  cases j with
  | zero=>
    calc
      _=f ((List.Vector.cons a v).get ⟨0,jh⟩) (hp _ (vecMemberGet _ _)):=vecPmapGet len f _ hp _
      _=f a (hp _ (List.Mem.head _)):=vecDepCongr f (vecConsHeadValue zero a v) _ _
      _=(List.Vector.cons (f a (hp _ (List.Mem.head _))) (vecPmap f v (fun x hx=>hp x (List.Mem.tail _ hx)))).get ⟨0,jh⟩:=(vecConsHeadValue zero _ _).symm
  | succ j=>
    let k:Fin n:=⟨j,(nLtIff _ _).mp (unshift n j ((nLtIff _ _).mpr jh))⟩
    change (vecPmap f (List.Vector.cons a v) hp).get k.succ=(List.Vector.cons _ _).get k.succ
    calc
      _=f ((List.Vector.cons a v).get k.succ) (hp _ (vecMemberGet _ _)):=vecPmapGet len f _ hp _
      _=f (v.get k) (hp _ (List.Mem.tail _ (vecMemberGet v k))):=vecDepCongr f (vecConsSuccValue shift a v k) _ _
      _=(vecPmap f v (fun x hx=>hp x (List.Mem.tail _ hx))).get k:=(vecPmapGet len f v (fun x hx=>hp x (List.Mem.tail _ hx)) k).symm
      _=(List.Vector.cons (f a (hp _ (List.Mem.head _))) (vecPmap f v (fun x hx=>hp x (List.Mem.tail _ hx)))).get k.succ:=(vecConsSuccValue shift _ _ _).symm
theorem vecPmapNil {α:Type u} {β:Type v} {p:α→Prop} (outside:VecOutside) (f:(a:α)→p a→β) (hp:∀ x∈(@List.Vector.nil α).toList,p x) :
    vecPmap f List.Vector.nil hp=List.Vector.nil :=
  vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))
theorem vecHeadMem {α:Type u} {n:Nat} (v:Vect α (n+1)) : v.head∈v.toList := by
  have h:0<v.val.length:=v.property.symm ▸ Nat.zero_lt_succ n
  cases v with
  | mk l e=>cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ h)
    | cons a l=>exact List.Mem.head _
theorem vecTailMem {α:Type u} {n:Nat} (v:Vect α (n+1)) {x:α} (hx:x∈v.tail.toList) : x∈v.toList := by
  have h:0<v.val.length:=v.property.symm ▸ Nat.zero_lt_succ n
  cases v with
  | mk l e=>cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ h)
    | cons a l=>exact List.Mem.tail _ hx
theorem vecPmapHead {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (len:VecLenUnique) (zero:VecZero)
    (f:(a:α)→p a→β) (v:Vect α (n+1)) (hp:∀ x∈v.toList,p x) :
    (vecPmap f v hp).head=f v.head (hp _ (vecHeadMem v)) := by
  calc
    _=(vecPmap f v hp).get (vecZeroIdx n):=(vecHeadValue zero _).symm
    _=f (v.get (vecZeroIdx n)) (hp _ (vecMemberGet v _)):=vecPmapGet len f v hp _
    _=f v.head (hp _ (vecHeadMem v)):=vecDepCongr f (vecHeadValue zero v) _ _
theorem vecPmapTail {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift)
    (f:(a:α)→p a→β) (v:Vect α (n+1)) (hp:∀ x∈v.toList,p x) :
    (vecPmap f v hp).tail=vecPmap f v.tail (fun x hx=>hp x (vecTailMem v hx)) := by
  apply vecExt outside
  intro i
  calc
    _=(vecPmap f v hp).get i.succ:=vecTailGetValue shift _ _
    _=f (v.get i.succ) (hp _ (vecMemberGet v _)):=vecPmapGet len f v hp _
    _=f (v.tail.get i) (hp _ (vecTailMem v (vecMemberGet v.tail i))):=vecDepCongr f (vecTailGetValue shift v i).symm _ _
    _=(vecPmap f v.tail (fun x hx=>hp x (vecTailMem v hx))).get i:=(vecPmapGet len f v.tail (fun x hx=>hp x (vecTailMem v hx)) i).symm
end Peanlib.ScopeListSum
