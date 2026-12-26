namespace Peanlib.ScopeListSum
universe u v w
abbrev Vect := List.Vector
abbrev VecLenUnique := ∀ n m,NLe n m→NLe m n→n=m
abbrev VecOutside := ∀ n i,(NLt i n→False)→NLe n i
abbrev VecShift := ∀ n i,NLt i n→NLt (i+1) (n+1)
abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1)→NLt i n
abbrev VecSingle := ∀ i,NLt i 1→i=0
abbrev VecZero := ∀ n,NLt 0 (n+1)
abbrev VecPositive := ∀ n i,NLt i n→NLt 0 n
abbrev VecComplement := ∀ n i j,i+j+1=n→NLt j n
abbrev VecAppendLeft := ∀ n m i,NLt i n→NLt i (n+m)
abbrev VecAppendRight := ∀ n m i,NLt i m→NLt (n+i) (n+m)

theorem vecEq {α:Type u} {n:Nat} (a b:Vect α n) (h:a.val=b.val) : a=b := by cases a;cases b;cases h;rfl

theorem vecLenValue {α:Type u} {n:Nat} (law:VecLenUnique) (a:Vect α n) : a.val.length=n :=
    law _ _ ((nLeIff _ _).mpr (Nat.le_of_eq a.property)) ((nLeIff _ _).mpr (Nat.le_of_eq a.property.symm))

theorem vecGetRaw {α:Type u} {n:Nat} (a:Vect α n) (i:Fin n) :
    a.get i=a.val.get ⟨i.val,a.property.symm ▸ i.isLt⟩ := by cases a;rfl

theorem vecOpt {α:Type u} {n:Nat} (a:Vect α n) (i:Nat) (hi:i<n) : a.val.rotGetOpt i=some (a.get ⟨i,hi⟩) := by
  rw [vecGetRaw,rotGetSome]

theorem vecOptChecked {α:Type u} {n:Nat} (law:VecLenUnique) (a:Vect α n) (i:Nat) (hi:i<n) : a.val.rotGetOpt i=some (a.get ⟨i,hi⟩) := by
  have hr:i<a.val.length:=(vecLenValue law a).symm ▸ hi
  exact (rotGetSome a.val i hr).trans (congrArg some (vecGetRaw a ⟨i,hi⟩).symm)

theorem vecExt {α:Type u} {n:Nat} (outside:VecOutside) (a b:Vect α n) (h:∀ i:Fin n,a.get i=b.get i) : a=b := by
  apply vecEq
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · rw [vecOpt a i hi,vecOpt b i hi,h ⟨i,hi⟩]
  · have h2:n≤i:=(nLeIff _ _).mp (outside n i (fun lt=>hi ((nLtIff _ _).mp lt)))
    rw [rotOptNone _ _ (a.property.symm ▸ h2),rotOptNone _ _ (b.property.symm ▸ h2)]

theorem vecGetTransport {α:Type u} {n:Nat} (a b:Vect α n) (h:a.val=b.val) (i:Fin n) : a.get i=b.get i := by
  apply Option.some.inj
  rw [←vecOpt a i.val i.isLt,←vecOpt b i.val i.isLt,h]

theorem vecToListInjective {α:Type u} {n:Nat} (outside:VecOutside) (a b:Vect α n) (h:a.toList=b.toList) : a=b :=
  vecExt outside a b (vecGetTransport a b h)

theorem vecEmptyValue {α:Type u} (outside:VecOutside) (a:Vect α 0) : a.toList=[] := by
  have eqv:=vecExt outside a List.Vector.nil (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))
  exact congrArg List.Vector.toList eqv

theorem vecConsValue {α:Type u} {n:Nat} (a:α) (v:Vect α n) : (List.Vector.cons a v).val=a::v.val := by cases v;rfl

theorem vecDecomp {α:Type u} {n:Nat} (zero:VecZero) (v:Vect α (n+1)) :
    List.Vector.cons v.head v.tail=v := by
  have hn:0<v.val.length:=v.property.symm ▸ (nLtIff _ _).mp (zero n)
  cases v with
  | mk l h=>
    cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ hn)
    | cons a l=>rfl

def vecZeroIdx (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩

theorem vecHeadValue {α:Type u} {n:Nat} (zero:VecZero) (a:Vect α (n+1)) :
    a.get (vecZeroIdx n)=a.head := by
  have hn:0<a.val.length:=a.property.symm ▸ (nLtIff _ _).mp (zero n)
  cases a with
  | mk l h=>cases l with | nil=>exact False.elim (Nat.not_lt_zero _ hn) | cons a l=>rfl

theorem vecConsHeadValue {α:Type u} {n:Nat} (zero:VecZero) (a:α) (v:Vect α n) : (List.Vector.cons a v).get (vecZeroIdx n)=a := by
  rw [vecHeadValue zero]
  cases v;rfl

theorem vecConsSuccValue {α:Type u} {n:Nat} (shift:VecShift) (a:α) (v:Vect α n) (i:Fin n) :
    (List.Vector.cons a v).get i.succ=v.get i := by
  have h1:i.val+1<n+1:=(nLtIff _ _).mp (shift n i.val ((nLtIff _ _).mpr i.isLt))
  change (List.Vector.cons a v).get ⟨i.val+1,h1⟩=v.get ⟨i.val,i.isLt⟩
  apply Option.some.inj
  rw [←vecOpt (List.Vector.cons a v) (i.val+1) h1,←vecOpt v i.val i.isLt,vecConsValue]
  rfl

theorem vecTailIndex {n:Nat} (i:Fin (n-1)) : i.val+1<n := by
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n=>exact Nat.succ_lt_succ i.isLt

theorem vecTailGetValue {α:Type u} {n:Nat} (shift:VecShift) (a:Vect α n) (i:Fin (n-1)) :
    a.tail.get i=a.get ⟨i.val+1,vecTailIndex i⟩ := by
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n=>
    have hi:i.val+1<n+1:=(nLtIff _ _).mp (shift n i.val ((nLtIff _ _).mpr i.isLt))
    apply Option.some.inj
    rw [←vecOpt a.tail i.val i.isLt,←vecOpt a (i.val+1) hi]
    cases a with
    | mk l h=>
      cases l with
      | nil=>exact False.elim (Nat.noConfusion h)
      | cons b l=>rfl

theorem vecSingleGet {α:Type u} (single:VecSingle) (zero:VecZero) (a:α) (i:Fin 1) : (List.Vector.cons a List.Vector.nil).get i=a := by
  have e:=single i.val ((nLtIff _ _).mpr i.isLt)
  have eq:i=vecZeroIdx 0:=Fin.ext e
  rw [eq,vecConsHeadValue zero]

theorem vecTailZero {α:Type u} (outside:VecOutside) (a:Vect α 1) : a.tail=List.Vector.nil :=
  vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))

theorem vecSingletonValue {α:Type u} (outside:VecOutside) (zero:VecZero) (a:Vect α 1) : a.toList=[a.head] := by
  have h:=vecDecomp zero a
  rw [vecTailZero outside a] at h
  exact congrArg List.Vector.toList h.symm

theorem vecHeadOpt {α:Type u} {n:Nat} (zero:VecZero) (a:Vect α (n+1)) : a.toList.head?=some a.head := by
  rw [rotHeadGet]
  change a.val.rotGetOpt 0=some a.head
  exact (vecOpt a 0 ((nLtIff _ _).mp (zero n))).trans (congrArg some (vecHeadValue zero a))

def vecMap {α:Type u} {β:Type v} {n:Nat} (f:α→β) (a:Vect α n) : Vect β n := ⟨a.val.map f,(rotMapLen f a.val).trans a.property⟩
def vecReplicate {α:Type u} (n:Nat) (a:α) : Vect α n := ⟨List.replicate n a,rotRepLen a n⟩
def vecMapTwo {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (f:α→β→γ) (a:Vect α n) (b:Vect β n) : Vect γ n :=
  ⟨List.zipWith f a.val b.val,(rotZipLen f a.val b.val (a.property.trans b.property.symm)).trans a.property⟩

theorem vecMapGet {α:Type u} {β:Type v} {n:Nat} (law:VecLenUnique) (f:α→β) (a:Vect α n) (i:Fin n) :
    (vecMap f a).get i=f (a.get i) := by
  have h:i.val<n:=i.isLt
  apply Option.some.inj
  rw [←vecOptChecked law (vecMap f a) i.val h]
  change (a.val.map f).rotGetOpt i.val=some (f (a.get i))
  rw [rotMapGet,vecOptChecked law a i.val h]
  rfl

theorem vecRepGet {α:Type u} {n:Nat} (law:VecLenUnique) (a:α) (i:Fin n) :
    (vecReplicate n a).get i=a := by
  apply Option.some.inj
  rw [←vecOptChecked law (vecReplicate n a) i.val i.isLt]
  exact rotRepGet a n i.val i.isLt

theorem vecMapTwoGet {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (law:VecLenUnique) (f:α→β→γ) (a:Vect α n) (b:Vect β n) (i:Fin n) :
    (vecMapTwo f a b).get i=f (a.get i) (b.get i) := by
  apply Option.some.inj
  rw [←vecOptChecked law (vecMapTwo f a b) i.val i.isLt]
  change (List.zipWith f a.val b.val).rotGetOpt i.val=some (f (a.get i) (b.get i))
  rw [rotZipGet,vecOptChecked law a i.val i.isLt,vecOptChecked law b i.val i.isLt]
  rfl

theorem vecNodupGetIff {α:Type u} {n:Nat} (law:VecLenUnique) (a:Vect α n) :
    a.toList.Nodup↔Function.Injective a.get := by
  constructor
  · intro hd i j e
    apply Fin.ext
    exact rotNodupGetInjective a.val hd i.val j.val ((vecLenValue law a).symm ▸ i.isLt) ((vecLenValue law a).symm ▸ j.isLt) ((vecGetRaw a i).symm.trans (e.trans (vecGetRaw a j)))
  · intro h
    apply rotNodupFromGet
    intro i j hi hj e
    exact congrArg Fin.val (h (show a.get ⟨i,(vecLenValue law a) ▸ hi⟩=a.get ⟨j,(vecLenValue law a) ▸ hj⟩ from (vecGetRaw a ⟨i,(vecLenValue law a) ▸ hi⟩).trans (e.trans (vecGetRaw a ⟨j,(vecLenValue law a) ▸ hj⟩).symm)))
theorem vecEqConsIff {α:Type u} {n:Nat} (zero:VecZero) (a:α) (v:Vect α (n+1)) (r:Vect α n) :
    v=List.Vector.cons a r↔v.head=a∧v.tail=r := by
  constructor
  · intro h;subst v
    cases r
    exact ⟨rfl,rfl⟩
  · intro h
    exact (vecDecomp zero v).symm.trans ((congrArg (fun b=>List.Vector.cons b v.tail) h.1).trans (congrArg (List.Vector.cons a) h.2))

theorem vecExistsCons {α:Type u} {n:Nat} (zero:VecZero) (v:Vect α (n+1)) : ∃ a,∃ r:Vect α n,v=List.Vector.cons a r := by
  exact ⟨v.head,v.tail,(vecDecomp zero v).symm⟩

theorem vecMapHeadValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (zero:VecZero) (v:Vect α (n+1)) (f:α→β) :
    (vecMap f v).head=f v.head := by
  rw [←vecHeadValue zero (vecMap f v),vecMapGet len,vecHeadValue zero v]

theorem vecMapTailValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (v:Vect α (n+1)) (f:α→β) :
    (vecMap f v).tail=vecMap f v.tail := by
  apply vecExt outside
  intro i
  rw [vecTailGetValue shift,vecMapGet len,vecMapGet len,vecTailGetValue shift]

theorem vecMapIdValue {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (v:Vect α n) : vecMap id v=v := by
  apply vecExt outside
  intro i
  exact vecMapGet len id v i

theorem vecMapListValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (v:Vect α n) (f:α→β) :
    (vecMap f v).toList=v.toList.map f := by
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · change (vecMap f v).val.rotGetOpt i=(v.val.map f).rotGetOpt i
    rw [vecOptChecked len _ i hi,rotMapGet,vecOptChecked len v i hi,vecMapGet len]
    rfl
  · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun e=>hi ((nLtIff _ _).mp e)))
    change (vecMap f v).val.rotGetOpt i=(v.val.map f).rotGetOpt i
    exact (rotOptNone _ _ ((vecLenValue len (vecMap f v)).symm ▸ hn)).trans (rotOptNone _ _ (((rotMapLen f v.val).trans (vecLenValue len v)).symm ▸ hn)).symm

theorem vecNonemptyBool {α:Type u} {n:Nat} (zero:VecZero) (v:Vect α (n+1)) : v.toList.isEmpty=false := by
  have h:0<v.val.length:=v.property.symm ▸ (nLtIff _ _).mp (zero n)
  cases v with
  | mk l hv=>cases l with | nil=>exact False.elim (Nat.not_lt_zero _ h) | cons a l=>rfl

theorem vecConsValPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (zero:VecZero) (a:α) (v:Vect α n) :
    (List.Vector.cons a v).val=a::v.val := by
  apply rotExtOpt
  intro i
  cases i with
  | zero=>
    exact (vecOptChecked len (List.Vector.cons a v) 0 ((nLtIff _ _).mp (zero n))).trans (congrArg some (vecConsHeadValue zero a v))
  | succ i=>
    by_cases hi:i<n
    · have hi':i+1<n+1:=(nLtIff _ _).mp (shift n i ((nLtIff _ _).mpr hi))
      exact (vecOptChecked len (List.Vector.cons a v) (i+1) hi').trans ((congrArg some (vecConsSuccValue shift a v ⟨i,hi⟩)).trans (vecOptChecked len v i hi).symm)
    · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun e=>hi ((nLtIff _ _).mp e)))
      have h1:(List.Vector.cons a v).val.length≤i+1:=(vecLenValue len _).symm ▸ Nat.succ_le_succ hn
      have h2:v.val.length≤i:=(vecLenValue len _).symm ▸ hn
      exact (rotOptNone _ _ h1).trans (rotOptNone _ _ h2).symm

theorem vecGetListPA {α:Type u} {n:Nat} (len:VecLenUnique) (v:Vect α n) (i:Fin n) :
    v.get i=v.toList.get (Fin.cast v.property.symm i) := by
  have hi:i.val<v.val.length:=(vecLenValue len v).symm ▸ i.isLt
  apply Option.some.inj
  exact (vecOptChecked len v i.val i.isLt).symm.trans (rotGetSome v.val i.val hi)
end Peanlib.ScopeListSum
